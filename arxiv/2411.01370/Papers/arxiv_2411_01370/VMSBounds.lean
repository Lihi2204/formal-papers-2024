module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01370.StochasticModels

/-!
# Substructure Optimal Solutions and Analytical VMS Bounds

Analytical closed-form substructure solutions (`SP-RMS`, `SP-RTS`), lower and upper bounds on
`vmsR`, tightness example on a two-branch scenario tree, and relative-gap model-choice guidelines
under standard Lean axioms.

## Main declarations

- `StochCapacityParams.substructureObj`, `IsSPRMSLPFeasible`, `IsSPRMSFeasible`,
  `IsSPRTSLPFeasible`, `IsSPRTSFeasible`, `qM`, `qT`, `qMLP`, `qTLP`: integer and LP substructure
  problems for fixed operational and excess-cost decisions `(y, u)`.
- `StochCapacityParams.xMSConstruct`, `etaMSConstruct`, `xTSConstruct`, `etaTSConstruct`,
  `xMSLPConstruct`, `etaMSLPConstruct`, `xTSLPConstruct`, `etaTSLPConstruct`,
  `isSPRMSOptimal_xMSConstruct`, `isSPRTSOptimal_xTSConstruct`, `qM_le_qT`: closed-form
  substructure optimizers and ordering.
- `StochCapacityParams.vmsRLB`, `vmsRLB_le_vmsR`, `vmsRLB1`, `vmsRLB1_le_vmsR`, `vmsRUB`,
  `vmsR_le_vmsRUB`: analytical lower and upper bounds on `vmsR`.
- `tightExampleParams`, `zTSR_tightExampleParams`, `zMSR_tightExampleParams`,
  `vmsR_tightExampleParams`, `vmsRLB_tightExampleParams`, `vmsRUB_tightExampleParams`,
  `ModelRecommendation`, `recommendModel`: tightness witness and relative-gap model-choice
  guidelines.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 3.1, Models `(12)`–`(13)`,
  Prop. 2, Remark 1, App. B: `substructureObj`, `qM`, `qT`,
  `xMSConstruct`, `etaMSConstruct`, `xTSConstruct`, `etaTSConstruct`, `qM_le_qT`.
- Section 3.2, Thm. 1 (`\label{thm:risk-averse-bound}`, Eq. `(14)` `\label{eq:LB}`), Cor. 1:
  `vmsRLB`, `vmsRLB_le_vmsR`, `vmsRLB1`, `vmsRLB1_le_vmsR`.
- Section 3.3, Thm. 2 (`\label{thm:risk-averse-upper-bound}`, Eq. `(15)` `\label{eq:UB}`):
  `vmsRUB`, `vmsRUB_nonneg`, `vmsR_le_vmsRUB`.
- Ex. 1, App. C, Sec. 3.4, Ex. 2:
  `tightExampleParams`, `vmsRLB_tightExampleParams`, `vmsRUB_tightExampleParams`, `recommendModel`,
  `recommendModel_tightExample_high`, `recommendModel_tightExample_low`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2411_01370

private lemma intCast_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℤ) :
    ((s.sup' hs f : ℤ) : ℝ) = s.sup' hs (fun a ↦ (f a : ℝ)) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun a ha ↦ by exact_mod_cast Finset.le_sup' f ha)
  obtain ⟨a, ha, hmax⟩ := s.exists_mem_eq_sup' hs f
  rw [hmax]; exact Finset.le_sup' (fun a ↦ (f a : ℝ)) ha

namespace StochCapacityParams

variable {T M N : ℕ} {V : Type*} [Fintype V] {tree : ScenarioTree T V}
  (P : StochCapacityParams T M N tree)

/-! ### Substructure problems SP-RMS(y*, u*) and SP-RTS(y*, u*) -/

/-- Substructure objective over capacity acquisitions `x` and VaR thresholds `eta`. -/
noncomputable def substructureObj (x : V → Fin M → ℝ) (eta : V → ℝ) : ℝ :=
  ∑ n : V, tree.prob n *
    ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x m i) + P.tildeLam n * eta n)

/-- Unfolding formula for `StochCapacityParams.substructureObj`. -/
lemma substructureObj_def (x : V → Fin M → ℝ) (eta : V → ℝ) :
    P.substructureObj x eta = ∑ n : V, tree.prob n *
      ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x m i) +
        P.tildeLam n * eta n) := rfl

private noncomputable def opExcessObj (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  ∑ n : V, tree.prob n *
    ((∑ i : Fin M, ∑ j : Fin N, P.tildeOp n i j * y n i j) + P.tildeAlpha n * u n)

private lemma extensiveObj_eq_substructureObj_add (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) :
    P.extensiveObj x eta y u = P.substructureObj x eta + P.opExcessObj y u :=
  P.extensiveObj_eq_add x eta y u

/-- LP feasibility predicate for the multistage substructure problem `SP-RMS(y, u)`. -/
def IsSPRMSLPFeasible (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℝ)
    (eta : V → ℝ) : Prop :=
  (∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, x m i) ∧
    (∀ n, n ≠ tree.root → P.nodeStageCost x y n - u n ≤ eta (tree.parent n)) ∧ (∀ n i, 0 ≤ x n i)

/-- Unfolding formula for `StochCapacityParams.IsSPRMSLPFeasible`. -/
lemma isSPRMSLPFeasible_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℝ)
    (eta : V → ℝ) : P.IsSPRMSLPFeasible y u x eta =
      ((∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, x m i) ∧
        (∀ n, n ≠ tree.root → P.nodeStageCost x y n - u n ≤ eta (tree.parent n)) ∧
        (∀ n i, 0 ≤ x n i)) := rfl

/-- Integer feasibility predicate for the multistage substructure problem `SP-RMS(y, u)`. -/
def IsSPRMSFeasible (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℤ)
    (eta : V → ℝ) : Prop := P.IsSPRMSLPFeasible y u (fun n i ↦ (x n i : ℝ)) eta

/-- LP feasibility predicate for the two-stage substructure problem `SP-RTS(y, u)`. -/
def IsSPRTSLPFeasible (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℝ)
    (eta : V → ℝ) : Prop := P.IsSPRMSLPFeasible y u x eta ∧
  ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t → x m = x n

/-- Integer feasibility predicate for the two-stage substructure problem `SP-RTS(y, u)`. -/
def IsSPRTSFeasible (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℤ)
    (eta : V → ℝ) : Prop := P.IsSPRTSLPFeasible y u (fun n i ↦ (x n i : ℝ)) eta

/-- LP optimality predicate for the multistage substructure problem `SP-RMS(y, u)`. -/
def IsSPRMSLPOptimal (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℝ)
    (eta : V → ℝ) : Prop := P.IsSPRMSLPFeasible y u x eta ∧
  ∀ x' eta', P.IsSPRMSLPFeasible y u x' eta' → P.substructureObj x eta ≤ P.substructureObj x' eta'

/-- Integer optimality predicate for the multistage substructure problem `SP-RMS(y, u)`. -/
def IsSPRMSOptimal (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℤ)
    (eta : V → ℝ) : Prop := P.IsSPRMSFeasible y u x eta ∧
  ∀ x' eta', P.IsSPRMSFeasible y u x' eta' →
    P.substructureObj (fun n i ↦ (x n i : ℝ)) eta ≤
      P.substructureObj (fun n i ↦ (x' n i : ℝ)) eta'

/-- LP optimality predicate for the two-stage substructure problem `SP-RTS(y, u)`. -/
def IsSPRTSLPOptimal (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℝ)
    (eta : V → ℝ) : Prop := P.IsSPRTSLPFeasible y u x eta ∧
  ∀ x' eta', P.IsSPRTSLPFeasible y u x' eta' → P.substructureObj x eta ≤ P.substructureObj x' eta'

/-- Integer optimality predicate for the two-stage substructure problem `SP-RTS(y, u)`. -/
def IsSPRTSOptimal (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (x : V → Fin M → ℤ)
    (eta : V → ℝ) : Prop := P.IsSPRTSFeasible y u x eta ∧
  ∀ x' eta', P.IsSPRTSFeasible y u x' eta' →
    P.substructureObj (fun n i ↦ (x n i : ℝ)) eta ≤
      P.substructureObj (fun n i ↦ (x' n i : ℝ)) eta'

/-- Optimal objective value `Q^M(y, u)` of the integer multistage substructure problem. -/
noncomputable def qM (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x eta, P.IsSPRMSFeasible y u x eta ∧
    P.substructureObj (fun n i ↦ (x n i : ℝ)) eta = v}

/-- Unfolding formula for `StochCapacityParams.qM`. -/
lemma qM_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.qM y u =
    sInf {v : ℝ | ∃ x eta, P.IsSPRMSFeasible y u x eta ∧
      P.substructureObj (fun n i ↦ (x n i : ℝ)) eta = v} := rfl

/-- Optimal objective value `Q^T(y, u)` of the integer two-stage substructure problem. -/
noncomputable def qT (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x eta, P.IsSPRTSFeasible y u x eta ∧
    P.substructureObj (fun n i ↦ (x n i : ℝ)) eta = v}

/-- Unfolding formula for `StochCapacityParams.qT`. -/
lemma qT_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.qT y u =
    sInf {v : ℝ | ∃ x eta, P.IsSPRTSFeasible y u x eta ∧
      P.substructureObj (fun n i ↦ (x n i : ℝ)) eta = v} := rfl

/-- Optimal objective value `Q^{MLP}(y, u)` of the LP multistage substructure problem. -/
noncomputable def qMLP (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x eta, P.IsSPRMSLPFeasible y u x eta ∧ P.substructureObj x eta = v}

/-- Unfolding formula for `StochCapacityParams.qMLP`. -/
lemma qMLP_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.qMLP y u =
    sInf {v : ℝ | ∃ x eta, P.IsSPRMSLPFeasible y u x eta ∧ P.substructureObj x eta = v} := rfl

/-- Optimal objective value `Q^{TLP}(y, u)` of the LP two-stage substructure problem. -/
noncomputable def qTLP (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x eta, P.IsSPRTSLPFeasible y u x eta ∧ P.substructureObj x eta = v}

/-- Unfolding formula for `StochCapacityParams.qTLP`. -/
lemma qTLP_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.qTLP y u =
    sInf {v : ℝ | ∃ x eta, P.IsSPRTSLPFeasible y u x eta ∧ P.substructureObj x eta = v} := rfl

private lemma isSPRMSLPFeasible_of_isMSLPFeasible {x : V → Fin M → ℝ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ} (h : P.IsMSLPFeasible x eta y u) :
    P.IsSPRMSLPFeasible y u x eta := ⟨h.2.1, fun n hn ↦ by linarith [h.2.2.1 n hn], h.2.2.2.1⟩

private lemma isMSLPFeasible_of_isSPRMSLPFeasible {x : V → Fin M → ℝ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hd : ∀ n j, ∑ i : Fin M, y n i j = P.demand n j) (hy : ∀ n i j, 0 ≤ y n i j)
    (hu : ∀ n, n ≠ tree.root → 0 ≤ u n) (hsp : P.IsSPRMSLPFeasible y u x eta) :
    P.IsMSLPFeasible x eta y u :=
  ⟨hd, hsp.1, fun n hn ↦ by linarith [hsp.2.1 n hn], hsp.2.2, hy, hu⟩

/-! ### Analytical closed-form constructors and telescoping identities -/

/-- Closed-form integer capacity acquisitions `x^{MS}` for `SP-RMS(y, u)`. -/
noncomputable def xMSConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) : ℤ :=
  if (tree.stage n).val = 0 then ⌈P.reqCap tree.root y i⌉
  else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ ⌈P.reqCap m y i⌉) -
    (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
      (fun m ↦ ⌈P.reqCap m y i⌉)

/-- Closed-form VaR thresholds `η^{MS}` for `SP-RMS(y, u)`. -/
noncomputable def etaMSConstruct (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then (tree.children n).sup' (tree.children_nonempty_of_lt hn)
    fun m ↦ P.nodeStageCost (fun l j ↦ (P.xMSConstruct y l j : ℝ)) y m - u m else 0

/-- Closed-form integer capacity acquisitions `x^{TS}` for `SP-RTS(y, u)`. -/
noncomputable def xTSConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) : ℤ :=
  if (tree.stage n).val = 0 then ⌈P.reqCap tree.root y i⌉
  else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦
      ⌈(tree.stageNodes (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
        (fun l ↦ P.reqCap l y i)⌉) -
    (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n)) (fun m ↦
      ⌈(tree.stageNodes (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
        (fun l ↦ P.reqCap l y i)⌉)

/-- Closed-form VaR thresholds `η^{TS}` for `SP-RTS(y, u)`. -/
noncomputable def etaTSConstruct (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then (tree.children n).sup' (tree.children_nonempty_of_lt hn)
    fun m ↦ P.nodeStageCost (fun l j ↦ (P.xTSConstruct y l j : ℝ)) y m - u m else 0

/-- Closed-form continuous capacity acquisitions `x^{MSLP}` for the LP multistage substructure. -/
noncomputable def xMSLPConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) : ℝ :=
  if (tree.stage n).val = 0 then P.reqCap tree.root y i
  else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ P.reqCap m y i) -
    (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
      (fun m ↦ P.reqCap m y i)

/-- Closed-form VaR thresholds `η^{MSLP}` for the LP multistage substructure. -/
noncomputable def etaMSLPConstruct (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then (tree.children n).sup' (tree.children_nonempty_of_lt hn)
    fun m ↦ P.nodeStageCost (P.xMSLPConstruct y) y m - u m else 0

/-- Closed-form continuous capacity acquisitions `x^{TSLP}` for the LP two-stage substructure. -/
noncomputable def xTSLPConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) : ℝ :=
  if (tree.stage n).val = 0 then P.reqCap tree.root y i
  else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦
      (tree.stageNodes (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
        (fun l ↦ P.reqCap l y i)) -
    (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n)) (fun m ↦
      (tree.stageNodes (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
        (fun l ↦ P.reqCap l y i))

/-- Closed-form VaR thresholds `η^{TSLP}` for the LP two-stage substructure. -/
noncomputable def etaTSLPConstruct (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then (tree.children n).sup' (tree.children_nonempty_of_lt hn)
    fun m ↦ P.nodeStageCost (P.xTSLPConstruct y) y m - u m else 0

/-- Telescoping ancestor sum for `xMSConstruct` (in `ℝ`). -/
theorem sum_ancestors_xMSConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    ∑ m ∈ tree.ancestors n, (P.xMSConstruct y m i : ℝ) =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)) := by
  have hint := tree.sum_ancestors_telescope (fun m ↦ P.xMSConstruct y m i)
    (fun m ↦ (tree.ancestors m).sup' (tree.ancestors_nonempty m) (fun l ↦ ⌈P.reqCap l y i⌉))
    (by simp [xMSConstruct, tree.stage_root, tree.ancestors_root])
    (fun m hm ↦ by simp [xMSConstruct, mt tree.stage_val_eq_zero_iff.mp hm]) n
  rw [← Int.cast_sum, hint, intCast_finset_sup']

/-- Telescoping ancestor sum for `xTSConstruct` (in `ℝ`). -/
theorem sum_ancestors_xTSConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    ∑ m ∈ tree.ancestors n, (P.xTSConstruct y m i : ℝ) =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦
        (⌈(tree.stageNodes (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
          (fun l ↦ P.reqCap l y i)⌉ : ℝ)) := by
  have hint := tree.sum_ancestors_telescope (fun m ↦ P.xTSConstruct y m i)
    (fun m ↦ (tree.ancestors m).sup' (tree.ancestors_nonempty m) (fun l ↦
      ⌈(tree.stageNodes (tree.stage l)).sup' (tree.stageNodes_nonempty (tree.stage l))
        (fun k ↦ P.reqCap k y i)⌉))
    (by simp [xTSConstruct, tree.stage_root, tree.ancestors_root, tree.stageNodes_zero])
    (fun m hm ↦ by simp [xTSConstruct, mt tree.stage_val_eq_zero_iff.mp hm]) n
  rw [← Int.cast_sum, hint, intCast_finset_sup']

/-- Telescoping ancestor sum for `xMSLPConstruct`. -/
theorem sum_ancestors_xMSLPConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    ∑ m ∈ tree.ancestors n, P.xMSLPConstruct y m i =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ P.reqCap m y i) :=
  tree.sum_ancestors_telescope (fun m ↦ P.xMSLPConstruct y m i)
    (fun m ↦ (tree.ancestors m).sup' (tree.ancestors_nonempty m) (fun l ↦ P.reqCap l y i))
    (by simp [xMSLPConstruct, tree.stage_root, tree.ancestors_root])
    (fun m hm ↦ by simp [xMSLPConstruct, mt tree.stage_val_eq_zero_iff.mp hm]) n

/-- Telescoping ancestor sum for `xTSLPConstruct`. -/
theorem sum_ancestors_xTSLPConstruct (y : V → Fin M → Fin N → ℝ) (n : V) (i : Fin M) :
    ∑ m ∈ tree.ancestors n, P.xTSLPConstruct y m i =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦
        (tree.stageNodes (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
          (fun l ↦ P.reqCap l y i)) :=
  tree.sum_ancestors_telescope (fun m ↦ P.xTSLPConstruct y m i) (fun m ↦ (tree.ancestors m).sup'
    (tree.ancestors_nonempty m) (fun l ↦ (tree.stageNodes (tree.stage l)).sup'
      (tree.stageNodes_nonempty (tree.stage l)) (fun k ↦ P.reqCap k y i)))
    (by simp [xTSLPConstruct, tree.stage_root, tree.ancestors_root, tree.stageNodes_zero])
    (fun m hm ↦ by simp [xTSLPConstruct, mt tree.stage_val_eq_zero_iff.mp hm]) n

/-! ### Optimality of the analytical substructure solutions -/

private lemma substructureObj_mono {x₁ x₂ : V → Fin M → ℝ} {eta₁ eta₂ : V → ℝ}
    (hx : ∀ n i, ∑ m ∈ tree.ancestors n, x₁ m i ≤ ∑ m ∈ tree.ancestors n, x₂ m i)
    (heta : ∀ n ∈ tree.nonLeaves, eta₁ n ≤ eta₂ n) :
    P.substructureObj x₁ eta₁ ≤ P.substructureObj x₂ eta₂ := by
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (tree.prob_nonneg n)
  · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx n i) (P.tildeMaint_nonneg n i)
  · by_cases hn : n ∈ tree.leaves
    · rw [P.tildeLam_of_mem_leaves hn]; simp
    · exact mul_le_mul_of_nonneg_left
        (heta n (tree.mem_nonLeaves_iff_notMem_leaves.mpr hn)) (P.tildeLam_nonneg n)

private lemma le_eta_of_sup_children {x₁ x₂ : V → Fin M → ℝ} {y : V → Fin M → Fin N → ℝ}
    {u eta₁ eta₂ : V → ℝ}
    (hx : ∀ n i, ∑ m ∈ tree.ancestors n, x₁ m i ≤ ∑ m ∈ tree.ancestors n, x₂ m i)
    (heta₁ : ∀ {n : V} (hn : (tree.stage n).val + 1 < T), eta₁ n = (tree.children n).sup'
      (tree.children_nonempty_of_lt hn) fun m ↦ P.nodeStageCost x₁ y m - u m)
    (heta₂ : ∀ m, m ≠ tree.root → P.nodeStageCost x₂ y m - u m ≤ eta₂ (tree.parent m))
    {n : V} (hn : n ∈ tree.nonLeaves) : eta₁ n ≤ eta₂ n := by
  rw [heta₁ (tree.mem_nonLeaves_iff.mp hn)]; refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hg : P.nodeStageCost x₁ y m ≤ P.nodeStageCost x₂ y m := by
    rw [nodeStageCost_def, nodeStageCost_def]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hx m i) (P.maintCost_nonneg (tree.stage m) i)) le_rfl
  exact (sub_le_sub_right hg (u m)).trans
    (tree.parent_eq_of_mem_children hm ▸ heta₂ m (tree.ne_root_of_mem_children hm))

private lemma sup_ancestors_stage_eq {α : Type*} [SemilatticeSup α] (tree : ScenarioTree T V)
    {g : Fin T → α} {t : Fin T} {m n : V} (hm : m ∈ tree.stageNodes t)
    (hn : n ∈ tree.stageNodes t) :
    (tree.ancestors m).sup' (tree.ancestors_nonempty m) (fun a ↦ g (tree.stage a)) =
      (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun a ↦ g (tree.stage a)) := by
  refine le_antisymm ?_ ?_ <;> refine Finset.sup'_le _ _ fun a ha ↦ ?_
  · have hs : tree.stage a ≤ tree.stage n := (tree.stage_le_of_mem_ancestors ha).trans_eq
      ((tree.mem_stageNodes_iff.mp hm).trans (tree.mem_stageNodes_iff.mp hn).symm)
    calc g (tree.stage a) = g (tree.stage (tree.ancestorAtStage n (tree.stage a) hs)) := by
          rw [tree.stage_ancestorAtStage]
      _ ≤ _ := Finset.le_sup' (fun b ↦ g (tree.stage b)) (tree.ancestorAtStage_mem_ancestors n _ hs)
  · have hs : tree.stage a ≤ tree.stage m := (tree.stage_le_of_mem_ancestors ha).trans_eq
      ((tree.mem_stageNodes_iff.mp hn).trans (tree.mem_stageNodes_iff.mp hm).symm)
    calc g (tree.stage a) = g (tree.stage (tree.ancestorAtStage m (tree.stage a) hs)) := by
          rw [tree.stage_ancestorAtStage]
      _ ≤ _ := Finset.le_sup' (fun b ↦ g (tree.stage b)) (tree.ancestorAtStage_mem_ancestors m _ hs)

private lemma stageConst_of_sup_ancestors {α : Type*} [Sub α] [SemilatticeSup α]
    (tree : ScenarioTree T V) {g : Fin T → Fin M → α} {x : V → Fin M → α}
    (hx : ∀ n i, x n i = if (tree.stage n).val = 0 then g ⟨0, tree.hT⟩ i
      else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun a ↦ g (tree.stage a) i) -
        (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
          (fun a ↦ g (tree.stage a) i))
    {t : Fin T} {m n : V} (hm : m ∈ tree.stageNodes t) (hn : n ∈ tree.stageNodes t) :
    x m = x n := by
  ext i; rw [hx m i, hx n i]
  have hst_m := tree.mem_stageNodes_iff.mp hm; have hst_n := tree.mem_stageNodes_iff.mp hn
  by_cases h0 : t.val = 0
  · simp [hst_m, hst_n, h0]
  · have hpm : tree.parent m ∈ tree.stageNodes ⟨t.val - 1, by omega⟩ := by
      rw [tree.mem_stageNodes_iff, Fin.ext_iff]
      have hs := tree.stage_parent m (tree.ne_root_iff_stage_pos.mpr (by rw [hst_m]; omega))
      rw [hst_m] at hs; dsimp; omega
    have hpn : tree.parent n ∈ tree.stageNodes ⟨t.val - 1, by omega⟩ := by
      rw [tree.mem_stageNodes_iff, Fin.ext_iff]
      have hs := tree.stage_parent n (tree.ne_root_iff_stage_pos.mpr (by rw [hst_n]; omega))
      rw [hst_n] at hs; dsimp; omega
    simp only [hst_m, hst_n, h0, ↓reduceIte]
    rw [sup_ancestors_stage_eq tree (g := fun s ↦ g s i) hm hn,
      sup_ancestors_stage_eq tree (g := fun s ↦ g s i) hpm hpn]

private lemma etaConstruct_feas (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) :
    ∀ n, n ≠ tree.root → P.nodeStageCost x y n - u n ≤
      (if hn : (tree.stage (tree.parent n)).val + 1 < T then
        (tree.children (tree.parent n)).sup' (tree.children_nonempty_of_lt hn) fun m ↦
          P.nodeStageCost x y m - u m else 0) := fun n hn ↦ by
  have hlt : (tree.stage (tree.parent n)).val + 1 < T := by
    rw [tree.stage_parent n hn]; exact (tree.stage n).isLt
  rw [dite_eq_left hlt]
  exact Finset.le_sup' (fun m ↦ P.nodeStageCost x y m - u m) (tree.mem_children_iff.mpr ⟨hn, rfl⟩)

/-- Closed-form optimality for the multistage integer substructure: `(xMSConstruct y,
etaMSConstruct y u)` is optimal for `SP-RMS(y, u)` whenever `y` is nonnegative. -/
theorem isSPRMSOptimal_xMSConstruct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.IsSPRMSOptimal y u (P.xMSConstruct y) (P.etaMSConstruct y u) := by
  let xc : V → Fin M → ℝ := fun n i ↦ (P.xMSConstruct y n i : ℝ)
  have hx_nn : ∀ n i, 0 ≤ xc n i := fun n i ↦ by
    dsimp only [xc, xMSConstruct]; split_ifs with h0
    · exact_mod_cast Int.ceil_nonneg (P.reqCap_nonneg (fun j ↦ hy tree.root i j))
    · exact_mod_cast sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦ Finset.le_sup'
        (fun l ↦ ⌈P.reqCap l y i⌉)
        (tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm))
  have hx_cap : ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, xc m i := fun n i ↦ by
    rw [P.sum_ancestors_xMSConstruct]
    exact (Int.le_ceil _).trans
      (Finset.le_sup' (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)) (tree.mem_ancestors_self n))
  refine ⟨⟨hx_cap, P.etaConstruct_feas xc y u, hx_nn⟩, fun x' eta' ⟨hcap', heta', hx'_nn⟩ ↦ ?_⟩
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, xc m i ≤
      ∑ m ∈ tree.ancestors n, (x' m i : ℝ) := fun n i ↦ by
    rw [P.sum_ancestors_xMSConstruct]; refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hceil : (⌈P.reqCap m y i⌉ : ℝ) ≤ ∑ l ∈ tree.ancestors m, (x' l i : ℝ) := by
      rw [← Int.cast_sum]; exact_mod_cast Int.ceil_le.mpr (by rw [Int.cast_sum]; exact hcap' m i)
    exact hceil.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (tree.ancestors_subset_of_mem_ancestors hm) (fun l _ _ ↦ hx'_nn l i))
  refine P.substructureObj_mono hcum fun n hn ↦ P.le_eta_of_sup_children hcum
    (fun {k} hk ↦ by simp only [etaMSConstruct, dite_eq_left hk]; rfl) heta' hn

/-- Closed-form optimal value identity `qM = substructureObj(xMSConstruct, etaMSConstruct)`. -/
theorem qM_eq_substructureObj_construct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.qM y u =
      P.substructureObj (fun n i ↦ (P.xMSConstruct y n i : ℝ)) (P.etaMSConstruct y u) :=
  have h := P.isSPRMSOptimal_xMSConstruct hy u
  IsLeast.csInf_eq ⟨⟨_, _, h.1, rfl⟩, by rintro _ ⟨x', eta', hf', rfl⟩; exact h.2 x' eta' hf'⟩

/-- Closed-form optimality for the two-stage integer substructure: `(xTSConstruct y,
etaTSConstruct y u)` is optimal for `SP-RTS(y, u)` whenever `y` is nonnegative. -/
theorem isSPRTSOptimal_xTSConstruct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.IsSPRTSOptimal y u (P.xTSConstruct y) (P.etaTSConstruct y u) := by
  let stageCeil : Fin T → Fin M → ℤ := fun s i ↦
    ⌈(tree.stageNodes s).sup' (tree.stageNodes_nonempty s) (fun l ↦ P.reqCap l y i)⌉
  let xc : V → Fin M → ℝ := fun n i ↦ (P.xTSConstruct y n i : ℝ)
  have hx_eq : ∀ n i, P.xTSConstruct y n i =
      if (tree.stage n).val = 0 then stageCeil ⟨0, tree.hT⟩ i
      else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun a ↦ stageCeil (tree.stage a) i)
        - (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
          (fun a ↦ stageCeil (tree.stage a) i) := fun n i ↦ by
    dsimp only [xTSConstruct, stageCeil]; simp [tree.stageNodes_zero]
  have hx_const : ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t →
      (fun i ↦ xc m i) = (fun i ↦ xc n i) := fun t m n hm hn ↦ by
    have h := stageConst_of_sup_ancestors tree hx_eq hm hn; ext i; simp [xc, congr_fun h i]
  have hx_nn : ∀ n i, 0 ≤ xc n i := fun n i ↦ by
    dsimp only [xc, xTSConstruct]; split_ifs with h0
    · exact_mod_cast Int.ceil_nonneg (P.reqCap_nonneg (fun j ↦ hy tree.root i j))
    · exact_mod_cast sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦ Finset.le_sup'
        (fun l ↦ stageCeil (tree.stage l) i)
        (tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm))
  have hx_cap : ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, xc m i := fun n i ↦ by
    rw [P.sum_ancestors_xTSConstruct]
    exact (Finset.le_sup' (fun l ↦ P.reqCap l y i) (tree.mem_stageNodes_iff.mpr rfl)).trans
      ((Int.le_ceil _).trans (Finset.le_sup' (fun m ↦ (stageCeil (tree.stage m) i : ℝ))
        (tree.mem_ancestors_self n)))
  refine ⟨⟨⟨hx_cap, P.etaConstruct_feas xc y u, hx_nn⟩, hx_const⟩,
    fun x' eta' ⟨⟨hcap', heta', hx'_nn⟩, hconst'⟩ ↦ ?_⟩
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, xc m i ≤
      ∑ m ∈ tree.ancestors n, (x' m i : ℝ) := fun n i ↦ by
    rw [P.sum_ancestors_xTSConstruct]; refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hsup_le : (tree.stageNodes (tree.stage m)).sup'
        (tree.stageNodes_nonempty (tree.stage m)) (fun l ↦ P.reqCap l y i) ≤
        ∑ k ∈ tree.ancestors m, (x' k i : ℝ) := Finset.sup'_le _ _ fun l hl ↦ by
      have heq := tree.sum_ancestors_eq_of_stage_const
        (fun s a b ha hb ↦ Int.cast_inj.mp (congr_fun (hconst' s a b ha hb) i))
        hl (tree.mem_stageNodes_iff.mpr rfl)
      exact (hcap' l i).trans_eq (by rw [← Int.cast_sum, ← Int.cast_sum, heq])
    have hceil_r : (stageCeil (tree.stage m) i : ℝ) ≤ ∑ k ∈ tree.ancestors m, (x' k i : ℝ) := by
      rw [← Int.cast_sum]; exact_mod_cast Int.ceil_le.mpr (by rw [Int.cast_sum]; exact hsup_le)
    exact hceil_r.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (tree.ancestors_subset_of_mem_ancestors hm) (fun k _ _ ↦ hx'_nn k i))
  refine P.substructureObj_mono hcum fun n hn ↦ P.le_eta_of_sup_children hcum
    (fun {k} hk ↦ by simp only [etaTSConstruct, dite_eq_left hk]; rfl) heta' hn

/-- Closed-form optimal value identity `qT = substructureObj(xTSConstruct, etaTSConstruct)`. -/
theorem qT_eq_substructureObj_construct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.qT y u =
      P.substructureObj (fun n i ↦ (P.xTSConstruct y n i : ℝ)) (P.etaTSConstruct y u) :=
  have h := P.isSPRTSOptimal_xTSConstruct hy u
  IsLeast.csInf_eq ⟨⟨_, _, h.1, rfl⟩, by rintro _ ⟨x', eta', hf', rfl⟩; exact h.2 x' eta' hf'⟩

/-- Closed-form optimality for the LP multistage substructure: `(xMSLPConstruct y,
etaMSLPConstruct y u)` is optimal for the LP relaxation of `SP-RMS(y, u)` whenever `y` is
nonnegative. -/
theorem isSPRMSLPOptimal_xMSLPConstruct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.IsSPRMSLPOptimal y u (P.xMSLPConstruct y) (P.etaMSLPConstruct y u) := by
  have hx_nn : ∀ n i, 0 ≤ P.xMSLPConstruct y n i := fun n i ↦ by
    dsimp only [xMSLPConstruct]; split_ifs with h0
    · exact P.reqCap_nonneg (fun j ↦ hy tree.root i j)
    · exact sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦ Finset.le_sup' (fun l ↦ P.reqCap l y i)
        (tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm))
  have hx_cap : ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, P.xMSLPConstruct y m i :=
    fun n i ↦ by
      rw [P.sum_ancestors_xMSLPConstruct]
      exact Finset.le_sup' (fun m ↦ P.reqCap m y i) (tree.mem_ancestors_self n)
  refine ⟨⟨hx_cap, P.etaConstruct_feas (P.xMSLPConstruct y) y u, hx_nn⟩,
    fun x' eta' ⟨hcap', heta', hx'_nn⟩ ↦ ?_⟩
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, P.xMSLPConstruct y m i ≤
      ∑ m ∈ tree.ancestors n, x' m i := fun n i ↦ by
    rw [P.sum_ancestors_xMSLPConstruct]
    exact Finset.sup'_le _ _ fun m hm ↦ (hcap' m i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (tree.ancestors_subset_of_mem_ancestors hm)
        fun l _ _ ↦ hx'_nn l i)
  refine P.substructureObj_mono hcum fun n hn ↦ P.le_eta_of_sup_children hcum
    (fun {k} hk ↦ by simp only [etaMSLPConstruct, dite_eq_left hk]) heta' hn

/-- Closed-form identity `qMLP = substructureObj(xMSLPConstruct, etaMSLPConstruct)`. -/
theorem qMLP_eq_substructureObj_construct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.qMLP y u = P.substructureObj (P.xMSLPConstruct y) (P.etaMSLPConstruct y u) :=
  have h := P.isSPRMSLPOptimal_xMSLPConstruct hy u
  IsLeast.csInf_eq ⟨⟨_, _, h.1, rfl⟩, by rintro _ ⟨x', eta', hf', rfl⟩; exact h.2 x' eta' hf'⟩

/-- Closed-form optimality for the LP two-stage substructure: `(xTSLPConstruct y,
etaTSLPConstruct y u)` is optimal for the LP relaxation of `SP-RTS(y, u)` whenever `y` is
nonnegative. -/
theorem isSPRTSLPOptimal_xTSLPConstruct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.IsSPRTSLPOptimal y u (P.xTSLPConstruct y) (P.etaTSLPConstruct y u) := by
  let stageMax : Fin T → Fin M → ℝ := fun s i ↦
    (tree.stageNodes s).sup' (tree.stageNodes_nonempty s) (fun l ↦ P.reqCap l y i)
  have hx_eq : ∀ n i, P.xTSLPConstruct y n i =
      if (tree.stage n).val = 0 then stageMax ⟨0, tree.hT⟩ i
      else (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun a ↦ stageMax (tree.stage a) i) -
        (tree.ancestors (tree.parent n)).sup' (tree.ancestors_nonempty (tree.parent n))
          (fun a ↦ stageMax (tree.stage a) i) := fun n i ↦ by
    dsimp only [xTSLPConstruct, stageMax]; simp [tree.stageNodes_zero]
  have hx_const : ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t →
      P.xTSLPConstruct y m = P.xTSLPConstruct y n :=
    fun t m n hm hn ↦ stageConst_of_sup_ancestors tree hx_eq hm hn
  have hx_nn : ∀ n i, 0 ≤ P.xTSLPConstruct y n i := fun n i ↦ by
    dsimp only [xTSLPConstruct]; split_ifs with h0
    · exact P.reqCap_nonneg (fun j ↦ hy tree.root i j)
    · exact sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦
        Finset.le_sup' (fun l ↦ stageMax (tree.stage l) i)
          (tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm))
  have hx_cap : ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, P.xTSLPConstruct y m i :=
    fun n i ↦ by
      rw [P.sum_ancestors_xTSLPConstruct]
      exact (Finset.le_sup' (fun l ↦ P.reqCap l y i) (tree.mem_stageNodes_iff.mpr rfl)).trans
        (Finset.le_sup' (fun m ↦ stageMax (tree.stage m) i) (tree.mem_ancestors_self n))
  refine ⟨⟨⟨hx_cap, P.etaConstruct_feas (P.xTSLPConstruct y) y u, hx_nn⟩, hx_const⟩,
    fun x' eta' ⟨⟨hcap', heta', hx'_nn⟩, hconst'⟩ ↦ ?_⟩
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, P.xTSLPConstruct y m i ≤
      ∑ m ∈ tree.ancestors n, x' m i := fun n i ↦ by
    rw [P.sum_ancestors_xTSLPConstruct]; refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hsup_le : stageMax (tree.stage m) i ≤ ∑ k ∈ tree.ancestors m, x' k i :=
      Finset.sup'_le _ _ fun l hl ↦ (hcap' l i).trans_eq (tree.sum_ancestors_eq_of_stage_const
        (fun s a b ha hb ↦ congr_fun (hconst' s a b ha hb) i) hl (tree.mem_stageNodes_iff.mpr rfl))
    exact hsup_le.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (tree.ancestors_subset_of_mem_ancestors hm) (fun k _ _ ↦ hx'_nn k i))
  refine P.substructureObj_mono hcum fun n hn ↦ P.le_eta_of_sup_children hcum
    (fun {k} hk ↦ by simp only [etaTSLPConstruct, dite_eq_left hk]) heta' hn

/-- Closed-form identity `qTLP = substructureObj(xTSLPConstruct, etaTSLPConstruct)`. -/
theorem qTLP_eq_substructureObj_construct {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.qTLP y u = P.substructureObj (P.xTSLPConstruct y) (P.etaTSLPConstruct y u) :=
  have h := P.isSPRTSLPOptimal_xTSLPConstruct hy u
  IsLeast.csInf_eq ⟨⟨_, _, h.1, rfl⟩, by rintro _ ⟨x', eta', hf', rfl⟩; exact h.2 x' eta' hf'⟩

/-- Ordering of substructure optimal values: for any `(y, u)` with `y` nonnegative,
`P.qM y u ≤ P.qT y u`. -/
theorem qM_le_qT {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j) (u : V → ℝ) :
    P.qM y u ≤ P.qT y u := by
  rw [P.qM_eq_substructureObj_construct hy u, P.qT_eq_substructureObj_construct hy u]
  exact (P.isSPRMSOptimal_xMSConstruct hy u).2 (P.xTSConstruct y) (P.etaTSConstruct y u)
    (P.isSPRTSOptimal_xTSConstruct hy u).1.1

/-! ### Lower and upper bounds on VMS_R -/

/-- Analytical lower bound `VMS_R^{LB}` computed from an optimal two-stage `(y*, u*)`. -/
noncomputable def vmsRLB (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
    tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
      ((tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈(tree.stageNodes
        (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
          (fun l ↦ P.reqCap l y i)⌉ : ℝ)) -
       (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)))) +
    ∑ n ∈ tree.nonLeaves.attach,
      tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
        (P.etaTSConstruct y u n.val - P.etaMSConstruct y u n.val)

/-- Unfolding formula for `StochCapacityParams.vmsRLB`. -/
lemma vmsRLB_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.vmsRLB y u =
    (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
      tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
        ((tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈(tree.stageNodes
          (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
            (fun l ↦ P.reqCap l y i)⌉ : ℝ)) -
         (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)))) +
      ∑ n ∈ tree.nonLeaves.attach,
        tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
          (P.etaTSConstruct y u n.val - P.etaMSConstruct y u n.val) := rfl

private lemma substructureObj_sub_eq_maint_add_eta (x₁ x₂ : V → Fin M → ℝ) (eta₁ eta₂ : V → ℝ) :
    P.substructureObj x₁ eta₁ - P.substructureObj x₂ eta₂ =
      (∑ i : Fin M, P.maintCost (tree.stage tree.root) i *
        (∑ m ∈ tree.ancestors tree.root, x₁ m i - ∑ m ∈ tree.ancestors tree.root, x₂ m i)) +
      (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
        tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
          (∑ m ∈ tree.ancestors n, x₁ m i - ∑ m ∈ tree.ancestors n, x₂ m i)) +
      ∑ n ∈ tree.nonLeaves.attach,
        tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
          (eta₁ n.val - eta₂ n.val) := by
  classical
  rw [substructureObj_def, substructureObj_def, ← Finset.sum_sub_distrib]
  have hpt : ∀ n : V, tree.prob n *
      ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x₁ m i) + P.tildeLam n * eta₁ n) -
      tree.prob n * ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x₂ m i) +
        P.tildeLam n * eta₂ n) =
      (tree.prob n * ∑ i : Fin M, P.tildeMaint n i *
        (∑ m ∈ tree.ancestors n, x₁ m i - ∑ m ∈ tree.ancestors n, x₂ m i)) +
      tree.prob n * P.tildeLam n * (eta₁ n - eta₂ n) := fun n ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [Finset.sum_congr rfl fun n _ ↦ hpt n, Finset.sum_add_distrib]; congr 1
  · have hpart : (Finset.univ : Finset V) =
        insert tree.root (Finset.univ.filter fun n : V ↦ (tree.stage n).val ≠ 0) := by
      ext n; by_cases h : n = tree.root <;> simp [h, tree.stage_val_eq_zero_iff]
    have hnot : tree.root ∉ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0) := by simp
    conv_lhs => rw [hpart, Finset.sum_insert hnot]
    congr 1
    · simp [tree.prob_root, P.tildeMaint_root]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hne : n ≠ tree.root := mt tree.stage_val_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2
      simp_rw [P.tildeMaint_of_ne_root hne, mul_assoc, ← Finset.mul_sum]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : V ↦ n ∈ tree.nonLeaves)]
    have hzero : ∑ n ∈ Finset.univ.filter (fun n : V ↦ n ∉ tree.nonLeaves),
        tree.prob n * P.tildeLam n * (eta₁ n - eta₂ n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [P.tildeLam_of_mem_leaves
        (not_not.mp (mt tree.mem_nonLeaves_iff_notMem_leaves.mpr (Finset.mem_filter.mp hn).2))]
    have hfilt : Finset.univ.filter (fun n : V ↦ n ∈ tree.nonLeaves) = tree.nonLeaves := by
      ext n; simp
    rw [hzero, add_zero, hfilt, ← Finset.sum_attach tree.nonLeaves]
    refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ ↦ ?_
    rw [P.tildeLam_of_lt (tree.mem_nonLeaves_iff.mp hn)]

/-- Exact identity `P.vmsRLB y u = P.qT y u - P.qM y u` when `y` is nonnegative. -/
theorem vmsRLB_eq_qT_sub_qM {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j) (u : V → ℝ) :
    P.vmsRLB y u = P.qT y u - P.qM y u := by
  rw [P.qT_eq_substructureObj_construct hy u, P.qM_eq_substructureObj_construct hy u,
    P.substructureObj_sub_eq_maint_add_eta, vmsRLB_def]
  simp_rw [P.sum_ancestors_xTSConstruct, P.sum_ancestors_xMSConstruct]
  have hroot : ∑ i : Fin M, P.maintCost (tree.stage tree.root) i *
      ((tree.ancestors tree.root).sup' (tree.ancestors_nonempty tree.root)
        (fun m ↦ (⌈(tree.stageNodes (tree.stage m)).sup'
          (tree.stageNodes_nonempty (tree.stage m)) (fun l ↦ P.reqCap l y i)⌉ : ℝ)) -
       (tree.ancestors tree.root).sup' (tree.ancestors_nonempty tree.root)
        (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [tree.ancestors_root, tree.stage_root, tree.stageNodes_zero]
  rw [hroot, zero_add]

/-- Nonnegativity of `P.vmsRLB y u`. -/
theorem vmsRLB_nonneg (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : 0 ≤ P.vmsRLB y u := by
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, (P.xMSConstruct y m i : ℝ) ≤
      ∑ m ∈ tree.ancestors n, (P.xTSConstruct y m i : ℝ) := fun n i ↦ by
    rw [P.sum_ancestors_xMSConstruct, P.sum_ancestors_xTSConstruct]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hceil : (⌈P.reqCap m y i⌉ : ℝ) ≤ (⌈(tree.stageNodes (tree.stage m)).sup'
        (tree.stageNodes_nonempty (tree.stage m)) (fun l ↦ P.reqCap l y i)⌉ : ℝ) := by
      exact_mod_cast Int.ceil_mono
        (Finset.le_sup' (fun l ↦ P.reqCap l y i) (tree.mem_stageNodes_iff.mpr rfl))
    exact hceil.trans (Finset.le_sup' (fun l ↦ (⌈(tree.stageNodes (tree.stage l)).sup'
      (tree.stageNodes_nonempty (tree.stage l)) (fun k ↦ P.reqCap k y i)⌉ : ℝ)) hm)
  have heta : ∀ n ∈ tree.nonLeaves, P.etaMSConstruct y u n ≤ P.etaTSConstruct y u n :=
    fun n hn ↦ P.le_eta_of_sup_children hcum
      (fun {k} hk ↦ by simp only [etaMSConstruct, dite_eq_left hk])
      (P.etaConstruct_feas (fun l j ↦ (P.xTSConstruct y l j : ℝ)) y u) hn
  rw [vmsRLB_def]
  refine add_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg
    (mul_nonneg (tree.prob_nonneg n) (P.one_sub_lam_nonneg (tree.stage n)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.maintCost_nonneg (tree.stage n) i) ?_))
    (Finset.sum_nonneg fun ⟨n, hn⟩ _ ↦ mul_nonneg
      (mul_nonneg (tree.prob_nonneg n) (P.lam_nonneg _)) (sub_nonneg.mpr (heta n hn)))
  have hsub := hcum n i; rw [P.sum_ancestors_xMSConstruct, P.sum_ancestors_xTSConstruct] at hsub
  exact sub_nonneg.mpr hsub

/-- Analytical lower bound on `vmsR` from two-stage integer optimality: for any optimal solution
`(x, eta, y, u)` to the two-stage integer model, `P.vmsRLB y u ≤ P.vmsR`. -/
theorem vmsRLB_le_vmsR {x : V → Fin M → ℤ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hopt : P.IsTSOptimal x eta y u) : P.vmsRLB y u ≤ P.vmsR := by
  have hy : ∀ n i j, 0 ≤ y n i j := hopt.1.1.2.2.2.2.1
  have hzTS : P.zTSR = P.qT y u + P.opExcessObj y u := by
    rw [← hopt.extensiveObj_eq_zTSR, P.extensiveObj_eq_substructureObj_add]
    congr 1; refine le_antisymm ?_ ?_
    · rw [P.qT_eq_substructureObj_construct hy u]
      have hfeas_ts : P.IsTSFeasible (P.xTSConstruct y) (P.etaTSConstruct y u) y u :=
        ⟨P.isMSLPFeasible_of_isSPRMSLPFeasible hopt.1.1.1 hy hopt.1.1.2.2.2.2.2
          (P.isSPRTSOptimal_xTSConstruct hy u).1.1, (P.isSPRTSOptimal_xTSConstruct hy u).1.2⟩
      have hle := hopt.2 (P.xTSConstruct y) (P.etaTSConstruct y u) y u hfeas_ts
      rw [P.extensiveObj_eq_substructureObj_add, P.extensiveObj_eq_substructureObj_add] at hle
      linarith
    · rw [P.qT_eq_substructureObj_construct hy u]
      exact (P.isSPRTSOptimal_xTSConstruct hy u).2 x eta
        ⟨P.isSPRMSLPFeasible_of_isMSLPFeasible hopt.1.1, hopt.1.2⟩
  have hzMS : P.zMSR ≤ P.qM y u + P.opExcessObj y u := by
    rw [P.qM_eq_substructureObj_construct hy u, ← P.extensiveObj_eq_substructureObj_add]
    exact P.zMSR_le_of_feasible (P.isMSLPFeasible_of_isSPRMSLPFeasible hopt.1.1.1 hy
      hopt.1.1.2.2.2.2.2 (P.isSPRMSOptimal_xMSConstruct hy u).1)
  rw [P.vmsRLB_eq_qT_sub_qM hy u, vmsR_def]; linarith

/-- Computationally tractable LP-based lower bound `VMS_R^{LB1}` using an optimal two-stage LP
solution `(y^{TSLP}, u^{TSLP})`. -/
noncomputable def vmsRLB1 (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  (∑ i : Fin M, P.maintCost (tree.stage tree.root) i *
      (P.reqCap tree.root y i - (⌈P.reqCap tree.root y i⌉ : ℝ))) +
    (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
      tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
        ((tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (tree.stageNodes
          (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m)) (fun l ↦ P.reqCap l y i)) -
         (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)))) +
    ∑ n ∈ tree.nonLeaves.attach,
      tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
        (P.etaTSLPConstruct y u n.val - P.etaMSConstruct y u n.val)

/-- Unfolding formula for `StochCapacityParams.vmsRLB1`. -/
lemma vmsRLB1_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.vmsRLB1 y u =
    (∑ i : Fin M, P.maintCost (tree.stage tree.root) i *
        (P.reqCap tree.root y i - (⌈P.reqCap tree.root y i⌉ : ℝ))) +
      (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
        tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
           ((tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (tree.stageNodes
             (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
               (fun l ↦ P.reqCap l y i)) -
            (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈P.reqCap m y i⌉ : ℝ)))) +
      ∑ n ∈ tree.nonLeaves.attach,
        tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
          (P.etaTSLPConstruct y u n.val - P.etaMSConstruct y u n.val) := rfl

private lemma vmsRLB1_eq_qTLP_sub_qM {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.vmsRLB1 y u = P.qTLP y u - P.qM y u := by
  rw [P.qTLP_eq_substructureObj_construct hy u, P.qM_eq_substructureObj_construct hy u,
    P.substructureObj_sub_eq_maint_add_eta, vmsRLB1_def]
  simp_rw [P.sum_ancestors_xTSLPConstruct, P.sum_ancestors_xMSConstruct]
  simp [tree.ancestors_root, tree.stage_root, tree.stageNodes_zero]

/-- Analytical LP-relaxation lower bound on `vmsR`: for any optimal solution `(x, eta, y, u)` to
the two-stage LP relaxation, `P.vmsRLB1 y u ≤ P.vmsR`. -/
theorem vmsRLB1_le_vmsR {x : V → Fin M → ℝ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hopt : P.IsTSLPOptimal x eta y u) : P.vmsRLB1 y u ≤ P.vmsR := by
  have hy : ∀ n i j, 0 ≤ y n i j := hopt.1.1.2.2.2.2.1
  have hzTSLP : P.qTLP y u + P.opExcessObj y u ≤ P.zTSR := by
    calc P.qTLP y u + P.opExcessObj y u
        ≤ P.substructureObj x eta + P.opExcessObj y u := by
          rw [P.qTLP_eq_substructureObj_construct hy u]
          exact add_le_add ((P.isSPRTSLPOptimal_xTSLPConstruct hy u).2 x eta
            ⟨P.isSPRMSLPFeasible_of_isMSLPFeasible hopt.1.1, hopt.1.2⟩) le_rfl
      _ = P.extensiveObj x eta y u := (P.extensiveObj_eq_substructureObj_add x eta y u).symm
      _ = P.zTSLP := hopt.extensiveObj_eq_zTSLP
      _ ≤ P.zTSR := P.zTSLP_le_zTSR
  have hzMS : P.zMSR ≤ P.qM y u + P.opExcessObj y u := by
    rw [P.qM_eq_substructureObj_construct hy u, ← P.extensiveObj_eq_substructureObj_add]
    exact P.zMSR_le_of_feasible (P.isMSLPFeasible_of_isSPRMSLPFeasible hopt.1.1.1 hy
      hopt.1.1.2.2.2.2.2 (P.isSPRMSOptimal_xMSConstruct hy u).1)
  rw [P.vmsRLB1_eq_qTLP_sub_qM hy u, vmsR_def]; linarith

/-- Nonnegative lower bound `max (P.vmsRLB1 y u) 0 ≤ P.vmsR` for any `TSLP`-optimal solution. -/
theorem max_vmsRLB1_zero_le_vmsR {x : V → Fin M → ℝ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ}
    {u : V → ℝ} (hopt : P.IsTSLPOptimal x eta y u) : max (P.vmsRLB1 y u) 0 ≤ P.vmsR :=
  max_le (P.vmsRLB1_le_vmsR hopt) P.vmsR_nonneg

/-- Analytical upper bound `VMS_R^{UB}` computed from an optimal multistage LP solution
`(y^{MSLP}, u^{MSLP})`. -/
noncomputable def vmsRUB (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  (∑ i : Fin M, P.maintCost (tree.stage tree.root) i *
      ((⌈P.reqCap tree.root y i⌉ : ℝ) - P.reqCap tree.root y i)) +
    (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
      tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
        ((tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈(tree.stageNodes
          (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
            (fun l ↦ P.reqCap l y i)⌉ : ℝ)) -
         (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ P.reqCap m y i))) +
    ∑ n ∈ tree.nonLeaves.attach,
      tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
        (P.etaTSConstruct y u n.val - P.etaMSLPConstruct y u n.val)

/-- Unfolding formula for `StochCapacityParams.vmsRUB`. -/
lemma vmsRUB_def (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : P.vmsRUB y u =
    (∑ i : Fin M, P.maintCost (tree.stage tree.root) i *
        ((⌈P.reqCap tree.root y i⌉ : ℝ) - P.reqCap tree.root y i)) +
      (∑ n ∈ Finset.univ.filter (fun n : V ↦ (tree.stage n).val ≠ 0),
        tree.prob n * (1 - P.lam (tree.stage n)) * ∑ i : Fin M, P.maintCost (tree.stage n) i *
          ((tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ (⌈(tree.stageNodes
            (tree.stage m)).sup' (tree.stageNodes_nonempty (tree.stage m))
              (fun l ↦ P.reqCap l y i)⌉ : ℝ)) -
           (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ P.reqCap m y i))) +
      ∑ n ∈ tree.nonLeaves.attach,
        tree.prob n.val * P.lam ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ *
          (P.etaTSConstruct y u n.val - P.etaMSLPConstruct y u n.val) := rfl

private lemma vmsRUB_eq_qT_sub_qMLP {y : V → Fin M → Fin N → ℝ} (hy : ∀ n i j, 0 ≤ y n i j)
    (u : V → ℝ) : P.vmsRUB y u = P.qT y u - P.qMLP y u := by
  rw [P.qT_eq_substructureObj_construct hy u, P.qMLP_eq_substructureObj_construct hy u,
    P.substructureObj_sub_eq_maint_add_eta, vmsRUB_def]
  simp_rw [P.sum_ancestors_xTSConstruct, P.sum_ancestors_xMSLPConstruct]
  simp [tree.ancestors_root, tree.stage_root, tree.stageNodes_zero]

/-- Nonnegativity of `P.vmsRUB y u`. -/
theorem vmsRUB_nonneg (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : 0 ≤ P.vmsRUB y u := by
  have hcum : ∀ n i, ∑ m ∈ tree.ancestors n, P.xMSLPConstruct y m i ≤
      ∑ m ∈ tree.ancestors n, (P.xTSConstruct y m i : ℝ) := fun n i ↦ by
    rw [P.sum_ancestors_xMSLPConstruct, P.sum_ancestors_xTSConstruct]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    exact ((Finset.le_sup' (fun l ↦ P.reqCap l y i) (tree.mem_stageNodes_iff.mpr rfl)).trans
      (Int.le_ceil _)).trans (Finset.le_sup' (fun l ↦ (⌈(tree.stageNodes (tree.stage l)).sup'
        (tree.stageNodes_nonempty (tree.stage l)) (fun k ↦ P.reqCap k y i)⌉ : ℝ)) hm)
  have heta : ∀ n ∈ tree.nonLeaves, P.etaMSLPConstruct y u n ≤ P.etaTSConstruct y u n :=
    fun n hn ↦ P.le_eta_of_sup_children hcum
      (fun {k} hk ↦ by simp only [etaMSLPConstruct, dite_eq_left hk])
      (P.etaConstruct_feas (fun l j ↦ (P.xTSConstruct y l j : ℝ)) y u) hn
  rw [vmsRUB_def]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (P.maintCost_nonneg _ i) (sub_nonneg.mpr (Int.le_ceil _)))
    (Finset.sum_nonneg fun n _ ↦ mul_nonneg
      (mul_nonneg (tree.prob_nonneg n) (P.one_sub_lam_nonneg (tree.stage n)))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.maintCost_nonneg (tree.stage n) i) ?_)))
    (Finset.sum_nonneg fun ⟨n, hn⟩ _ ↦ mul_nonneg
      (mul_nonneg (tree.prob_nonneg n) (P.lam_nonneg _)) (sub_nonneg.mpr (heta n hn)))
  have hsub := hcum n i; rw [P.sum_ancestors_xMSLPConstruct, P.sum_ancestors_xTSConstruct] at hsub
  exact sub_nonneg.mpr hsub

/-- Analytical upper bound on `vmsR` from multistage LP optimality: for any optimal solution
`(x, eta, y, u)` to the multistage LP relaxation, `P.vmsR ≤ P.vmsRUB y u`. -/
theorem vmsR_le_vmsRUB {x : V → Fin M → ℝ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hopt : P.IsMSLPOptimal x eta y u) : P.vmsR ≤ P.vmsRUB y u := by
  have hy : ∀ n i j, 0 ≤ y n i j := hopt.1.2.2.2.2.1
  have hzMS : P.qMLP y u + P.opExcessObj y u ≤ P.zMSR := by
    calc P.qMLP y u + P.opExcessObj y u
        ≤ P.substructureObj x eta + P.opExcessObj y u := by
          rw [P.qMLP_eq_substructureObj_construct hy u]
          exact add_le_add ((P.isSPRMSLPOptimal_xMSLPConstruct hy u).2 x eta
            (P.isSPRMSLPFeasible_of_isMSLPFeasible hopt.1)) le_rfl
      _ = P.extensiveObj x eta y u := (P.extensiveObj_eq_substructureObj_add x eta y u).symm
      _ = P.zMSLP := hopt.extensiveObj_eq_zMSLP
      _ ≤ P.zMSR := P.zMSLP_le_zMSR
  have hzTS : P.zTSR ≤ P.qT y u + P.opExcessObj y u := by
    rw [P.qT_eq_substructureObj_construct hy u, ← P.extensiveObj_eq_substructureObj_add]
    exact P.zTSR_le_of_feasible
      ⟨P.isMSLPFeasible_of_isSPRMSLPFeasible hopt.1.1 hy hopt.1.2.2.2.2.2
        (P.isSPRTSOptimal_xTSConstruct hy u).1.1, (P.isSPRTSOptimal_xTSConstruct hy u).1.2⟩
  rw [P.vmsRUB_eq_qT_sub_qMLP hy u, vmsR_def]; linarith

end StochCapacityParams

/-! ### Example 1 and Appendix C: Tightness of the analytical lower bound -/

/-- Problem parameters for the tight two-stage two-branch example (`h = 50`, `d = (0, 50, 150)`,
`α = 1/2`, maintenance cost `f`, operational cost `c`, and risk attitude `λ`). -/
noncomputable def tightExampleParams (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : StochCapacityParams 2 1 1 twoStageTwoBranchTree where
  hM := Nat.one_pos; hN := Nat.one_pos
  maintCost := fun _ _ ↦ f; opCost := fun _ _ _ ↦ c; unitCap := fun _ _ ↦ 50
  demand := fun | .root => fun _ ↦ 0 | .left => fun _ ↦ 50 | .right => fun _ ↦ 150
  lam := fun _ ↦ lam; alpha := fun _ ↦ 1 / 2
  maintCost_nonneg := fun _ _ ↦ hf; opCost_nonneg := fun _ _ _ ↦ hc
  unitCap_pos := fun _ _ ↦ by norm_num
  demand_nonneg := by rintro (_ | _ | _) _; all_goals norm_num
  lam_mem := fun _ ↦ hlam; alpha_mem := fun _ ↦ by constructor <;> norm_num

/-- Optimal customer allocation for `tightExampleParams`. -/
def tightExampleY : TwoStageThreeNode → Fin 1 → Fin 1 → ℝ
  | .root => fun _ _ ↦ 0 | .left => fun _ _ ↦ 50 | .right => fun _ _ ↦ 150

/-- Optimal two-stage capacity plan for `tightExampleParams`. -/
def tightExampleXTS : TwoStageThreeNode → Fin 1 → ℤ
  | .root => fun _ ↦ 0 | .left => fun _ ↦ 3 | .right => fun _ ↦ 3

/-- Optimal two-stage VaR threshold for `tightExampleParams`. -/
def tightExampleEtaTS (f c : ℝ) : TwoStageThreeNode → ℝ | .root => 3 * f + 50 * c | _ => 0

/-- Optimal two-stage excess cost for `tightExampleParams`. -/
def tightExampleUTS (c : ℝ) : TwoStageThreeNode → ℝ | .right => 100 * c | _ => 0

/-- Optimal multistage capacity plan for `tightExampleParams`. -/
def tightExampleXMS : TwoStageThreeNode → Fin 1 → ℤ
  | .root => fun _ ↦ 0 | .left => fun _ ↦ 1 | .right => fun _ ↦ 3

/-- Optimal multistage VaR threshold for `tightExampleParams`. -/
def tightExampleEtaMS (f c : ℝ) : TwoStageThreeNode → ℝ | .root => f + 50 * c | _ => 0

/-- Optimal multistage excess cost for `tightExampleParams`. -/
def tightExampleUMS (f c : ℝ) : TwoStageThreeNode → ℝ | .right => 2 * f + 100 * c | _ => 0

private lemma tightExample_ancestors_left :
    twoStageTwoBranchTree.ancestors .left = {.left, .root} := by
  classical
  have h := twoStageTwoBranchTree.ancestors_eq_insert_of_ne_root (n := .left) (by decide)
  change twoStageTwoBranchTree.ancestors .left =
    insert .left (twoStageTwoBranchTree.ancestors twoStageTwoBranchTree.root) at h
  rwa [twoStageTwoBranchTree.ancestors_root] at h

private lemma tightExample_ancestors_right :
    twoStageTwoBranchTree.ancestors .right = {.right, .root} := by
  classical
  have h := twoStageTwoBranchTree.ancestors_eq_insert_of_ne_root (n := .right) (by decide)
  change twoStageTwoBranchTree.ancestors .right =
    insert .right (twoStageTwoBranchTree.ancestors twoStageTwoBranchTree.root) at h
  rwa [twoStageTwoBranchTree.ancestors_root] at h

private lemma tightExample_stageNodes_one :
    twoStageTwoBranchTree.stageNodes ⟨1, by decide⟩ = {.left, .right} := by
  ext n
  have hst0 : twoStageTwoBranchTree.stage .root = ⟨0, by decide⟩ := rfl
  have hstL : twoStageTwoBranchTree.stage .left = ⟨1, by decide⟩ := rfl
  have hstR : twoStageTwoBranchTree.stage .right = ⟨1, by decide⟩ := rfl
  rw [ScenarioTree.mem_stageNodes_iff]; cases n <;> simp [hst0, hstL, hstR]

private lemma tightExample_nonLeaves : twoStageTwoBranchTree.nonLeaves = {.root} := by
  ext n
  have hst0 : twoStageTwoBranchTree.stage .root = ⟨0, by decide⟩ := rfl
  have hstL : twoStageTwoBranchTree.stage .left = ⟨1, by decide⟩ := rfl
  have hstR : twoStageTwoBranchTree.stage .right = ⟨1, by decide⟩ := rfl
  rw [ScenarioTree.mem_nonLeaves_iff]; cases n <;> simp [hst0, hstL, hstR]

private lemma tightExample_extensiveObj_eval (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (x : TwoStageThreeNode → Fin 1 → ℝ)
    (eta : TwoStageThreeNode → ℝ) (y : TwoStageThreeNode → Fin 1 → Fin 1 → ℝ)
    (u : TwoStageThreeNode → ℝ) :
    (tightExampleParams f c lam hf hc hlam).extensiveObj x eta y u =
      f * x .root 0 + (1 / 2) * (1 - lam) * (f * (x .root 0 + x .left 0) + c * y .left 0 0) +
        (1 / 2) * (1 - lam) * (f * (x .root 0 + x .right 0) + c * y .right 0 0) +
        c * y .root 0 0 + lam * (eta .root + u .left + u .right) := by
  let P := tightExampleParams f c lam hf hc hlam; rw [P.extensiveObj_def]
  have huniv : (Finset.univ : Finset TwoStageThreeNode) = {.root, .left, .right} := by
    ext n; cases n <;> simp
  rw [huniv, Finset.sum_insert (by decide : TwoStageThreeNode.root ∉ ({.left, .right} : Finset _)),
    Finset.sum_pair (by decide)]
  have hrt : TwoStageThreeNode.root = twoStageTwoBranchTree.root := rfl
  have htm0 : P.tildeMaint .root 0 = f := by rw [hrt, P.tildeMaint_root]; rfl
  have htmL : P.tildeMaint .left 0 = (1 - lam) * f := by
    rw [P.tildeMaint_of_ne_root (by decide)]; rfl
  have htmR : P.tildeMaint .right 0 = (1 - lam) * f := by
    rw [P.tildeMaint_of_ne_root (by decide)]; rfl
  have hto0 : P.tildeOp .root 0 0 = c := by rw [hrt, P.tildeOp_root]; rfl
  have htoL : P.tildeOp .left 0 0 = (1 - lam) * c := by rw [P.tildeOp_of_ne_root (by decide)]; rfl
  have htoR : P.tildeOp .right 0 0 = (1 - lam) * c := by rw [P.tildeOp_of_ne_root (by decide)]; rfl
  have htl0 : P.tildeLam .root = lam := by rw [P.tildeLam_of_lt (by decide)]; rfl
  have htlL : P.tildeLam .left = 0 := P.tildeLam_of_mem_leaves (by simp)
  have htlR : P.tildeLam .right = 0 := P.tildeLam_of_mem_leaves (by simp)
  have hta0 : P.tildeAlpha .root = 0 := by rw [hrt, P.tildeAlpha_root]
  have htaL : P.tildeAlpha .left = lam / (1 - 1 / 2) := by
    rw [P.tildeAlpha_of_ne_root (by decide)]; rfl
  have htaR : P.tildeAlpha .right = lam / (1 - 1 / 2) := by
    rw [P.tildeAlpha_of_ne_root (by decide)]; rfl
  have hanc0 : twoStageTwoBranchTree.ancestors .root = {.root} :=
    twoStageTwoBranchTree.ancestors_root
  simp only [Fin.sum_univ_one, hanc0, tightExample_ancestors_left, tightExample_ancestors_right,
    Finset.sum_singleton, htm0, htmL, htmR, hto0, htoL, htoR, htl0, htlL, htlR, hta0, htaL, htaR]
  simp_rw [Finset.sum_pair (by decide : TwoStageThreeNode.left ≠ .root),
    Finset.sum_pair (by decide : TwoStageThreeNode.right ≠ .root)]
  have hp0 : twoStageTwoBranchTree.prob .root = 1 := rfl
  have hpL : twoStageTwoBranchTree.prob .left = 1 / 2 := rfl
  have hpR : twoStageTwoBranchTree.prob .right = 1 / 2 := rfl
  rw [hp0, hpL, hpR]; ring

private lemma tightExample_feas_bounds {f c lam : ℝ} {hf : 0 ≤ f} {hc : 0 ≤ c}
    {hlam : lam ∈ Set.Icc (0 : ℝ) 1} {x : TwoStageThreeNode → Fin 1 → ℝ}
    {eta : TwoStageThreeNode → ℝ} {y : TwoStageThreeNode → Fin 1 → Fin 1 → ℝ}
    {u : TwoStageThreeNode → ℝ}
    (hfeas : (tightExampleParams f c lam hf hc hlam).IsMSLPFeasible x eta y u) :
    y .root 0 0 = 0 ∧ y .left 0 0 = 50 ∧ y .right 0 0 = 150 ∧
      1 ≤ x .root 0 + x .left 0 ∧ 3 ≤ x .root 0 + x .right 0 ∧
      f * (x .root 0 + x .right 0) + 150 * c ≤ u .right + eta .root := by
  have hy0 : y .root 0 0 = 0 := by simpa [tightExampleParams] using hfeas.1 .root 0
  have hyL : y .left 0 0 = 50 := by simpa [tightExampleParams] using hfeas.1 .left 0
  have hyR : y .right 0 0 = 150 := by simpa [tightExampleParams] using hfeas.1 .right 0
  have huL : (tightExampleParams f c lam hf hc hlam).unitCap
      (twoStageTwoBranchTree.stage .left) 0 = 50 := rfl
  have huR : (tightExampleParams f c lam hf hc hlam).unitCap
      (twoStageTwoBranchTree.stage .right) 0 = 50 := rfl
  have hcapL : 1 ≤ x .root 0 + x .left 0 := by
    have h := hfeas.2.1 .left 0
    rw [StochCapacityParams.reqCap_def, tightExample_ancestors_left, Finset.sum_pair (by decide),
      Fin.sum_univ_one, hyL, huL] at h; linarith
  have hcapR : 3 ≤ x .root 0 + x .right 0 := by
    have h := hfeas.2.1 .right 0
    rw [StochCapacityParams.reqCap_def, tightExample_ancestors_right, Finset.sum_pair (by decide),
      Fin.sum_univ_one, hyR, huR] at h; linarith
  have hcostR : f * (x .root 0 + x .right 0) + 150 * c ≤ u .right + eta .root := by
    have h := hfeas.2.2.1 .right (by decide)
    rw [StochCapacityParams.nodeStageCost_def, tightExample_ancestors_right, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, Finset.sum_pair (by decide)] at h
    have hm : (tightExampleParams f c lam hf hc hlam).maintCost
        (twoStageTwoBranchTree.stage .right) 0 = f := rfl
    have ho : (tightExampleParams f c lam hf hc hlam).opCost
        (twoStageTwoBranchTree.stage .right) 0 0 = c := rfl
    have hp : twoStageTwoBranchTree.parent .right = .root := rfl
    rw [hyR, hm, ho, hp] at h; linarith
  exact ⟨hy0, hyL, hyR, hcapL, hcapR, hcostR⟩

private lemma tightExample_mslpFeasible_of {f c lam : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {x : TwoStageThreeNode → Fin 1 → ℝ}
    {eta u : TwoStageThreeNode → ℝ}
    (hx0 : 0 ≤ x .root 0) (hxL : 1 ≤ x .root 0 + x .left 0) (hxR : 3 ≤ x .root 0 + x .right 0)
    (hxnnL : 0 ≤ x .left 0) (hxnnR : 0 ≤ x .right 0)
    (hcL : f * (x .root 0 + x .left 0) + 50 * c ≤ u .left + eta .root)
    (hcR : f * (x .root 0 + x .right 0) + 150 * c ≤ u .right + eta .root)
    (huL : 0 ≤ u .left) (huR : 0 ≤ u .right) :
    (tightExampleParams f c lam hf hc hlam).IsMSLPFeasible x eta tightExampleY u := by
  have hmL : (tightExampleParams f c lam hf hc hlam).maintCost
      (twoStageTwoBranchTree.stage .left) 0 = f := rfl
  have hmR : (tightExampleParams f c lam hf hc hlam).maintCost
      (twoStageTwoBranchTree.stage .right) 0 = f := rfl
  have hoL : (tightExampleParams f c lam hf hc hlam).opCost
      (twoStageTwoBranchTree.stage .left) 0 0 = c := rfl
  have hoR : (tightExampleParams f c lam hf hc hlam).opCost
      (twoStageTwoBranchTree.stage .right) 0 0 = c := rfl
  have huL' : (tightExampleParams f c lam hf hc hlam).unitCap
      (twoStageTwoBranchTree.stage .left) 0 = 50 := rfl
  have huR' : (tightExampleParams f c lam hf hc hlam).unitCap
      (twoStageTwoBranchTree.stage .right) 0 = 50 := rfl
  have hpL : twoStageTwoBranchTree.parent .left = .root := rfl
  have hpR : twoStageTwoBranchTree.parent .right = .root := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | _) j <;> simp [tightExampleY, tightExampleParams, Fin.eq_zero j]
  · rintro (_ | _ | _) i
    · have hanc0 : twoStageTwoBranchTree.ancestors .root = {.root} :=
        twoStageTwoBranchTree.ancestors_root
      simp [StochCapacityParams.reqCap_def, tightExampleY, hanc0, tightExampleParams,
        Fin.eq_zero i, hx0]
    · rw [StochCapacityParams.reqCap_def, tightExample_ancestors_left, Finset.sum_pair (by decide)]
      simp only [Fin.eq_zero i, Fin.sum_univ_one, tightExampleY, huL']; linarith
    · rw [StochCapacityParams.reqCap_def, tightExample_ancestors_right, Finset.sum_pair (by decide)]
      simp only [Fin.eq_zero i, Fin.sum_univ_one, tightExampleY, huR']; linarith
  · rintro (_ | _ | _) hne
    · exact absurd rfl hne
    · rw [StochCapacityParams.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, tightExample_ancestors_left, Finset.sum_pair (by decide)]
      simp only [tightExampleY, hmL, hoL, hpL]; linarith
    · rw [StochCapacityParams.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, tightExample_ancestors_right, Finset.sum_pair (by decide)]
      simp only [tightExampleY, hmR, hoR, hpR]; linarith
  · rintro (_ | _ | _) i; all_goals simpa [Fin.eq_zero i]
  · rintro (_ | _ | _) i j <;> simp [tightExampleY]
  · rintro (_ | _ | _) hne <;> first | exact absurd rfl hne | assumption

/-- Explicit optimal two-stage integer solution for `tightExampleParams`. -/
theorem isTSOptimal_tightExample (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).IsTSOptimal tightExampleXTS
      (tightExampleEtaTS f c) tightExampleY (tightExampleUTS c) := by
  let P := tightExampleParams f c lam hf hc hlam
  have heval : P.extensiveObj (fun n i ↦ (tightExampleXTS n i : ℝ)) (tightExampleEtaTS f c)
      tightExampleY (tightExampleUTS c) = 3 * f + 100 * c + 50 * lam * c := by
    rw [tightExample_extensiveObj_eval]
    simp [tightExampleXTS, tightExampleEtaTS, tightExampleY, tightExampleUTS]; ring
  refine ⟨⟨tightExample_mslpFeasible_of hf hc hlam (by norm_num [tightExampleXTS])
    (by norm_num [tightExampleXTS]) (by norm_num [tightExampleXTS])
    (by norm_num [tightExampleXTS]) (by norm_num [tightExampleXTS])
    (by simp [tightExampleXTS, tightExampleUTS, tightExampleEtaTS]; linarith)
    (by simp [tightExampleXTS, tightExampleUTS, tightExampleEtaTS]; linarith)
    (by norm_num [tightExampleUTS]) (by dsimp [tightExampleUTS]; positivity), ?_⟩, ?_⟩
  · intro t m n hm hn
    have hst := (twoStageTwoBranchTree.mem_stageNodes_iff.mp hm).trans
      (twoStageTwoBranchTree.mem_stageNodes_iff.mp hn).symm
    rcases m with _ | _ | _ <;> rcases n with _ | _ | _ <;>
      first | rfl | exact absurd hst (by decide)
  · intro x' eta' y' u' ⟨hfeas', hconst'⟩
    rw [heval, tightExample_extensiveObj_eval]
    obtain ⟨hy0, hyL, hyR, _, hcapR, hcostR⟩ := tightExample_feas_bounds hfeas'
    have hxLR : (x' .left 0 : ℝ) = (x' .right 0 : ℝ) := by
      have h := congr_fun (hconst' ⟨1, by decide⟩ .left .right
        (by rw [tightExample_stageNodes_one]; simp)
        (by rw [tightExample_stageNodes_one]; simp)) 0
      simpa using h
    have hx0_nn : (0 : ℝ) ≤ (x' .root 0 : ℝ) := hfeas'.2.2.2.1 .root 0
    have huL_nn : 0 ≤ u' .left := hfeas'.2.2.2.2.2 .left (by decide)
    have hlam0 := hlam.1; have h1lam := sub_nonneg.mpr hlam.2
    rw [hy0, hyL, hyR]
    have h0 : 0 ≤ f * (x' .root 0 : ℝ) := mul_nonneg hf hx0_nn
    have h1 : f * 3 ≤ f * ((x' .root 0 : ℝ) + (x' .right 0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcapR hf
    have h2 : f * 3 ≤ f * ((x' .root 0 : ℝ) + (x' .left 0 : ℝ)) := by rw [hxLR]; exact h1
    have h3 : 3 * f + 150 * c ≤ eta' .root + u' .left + u' .right := by linarith
    nlinarith

/-- Explicit optimal multistage LP (and integer) solution for `tightExampleParams`. -/
theorem isMSLPOptimal_tightExample (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).IsMSLPOptimal
      (fun n i ↦ (tightExampleXMS n i : ℝ)) (tightExampleEtaMS f c) tightExampleY
      (tightExampleUMS f c) := by
  let P := tightExampleParams f c lam hf hc hlam
  have heval : P.extensiveObj (fun n i ↦ (tightExampleXMS n i : ℝ)) (tightExampleEtaMS f c)
      tightExampleY (tightExampleUMS f c) = 2 * f + 100 * c + lam * f + 50 * lam * c := by
    rw [tightExample_extensiveObj_eval]
    simp [tightExampleXMS, tightExampleEtaMS, tightExampleY, tightExampleUMS]; ring
  refine ⟨tightExample_mslpFeasible_of hf hc hlam (by norm_num [tightExampleXMS])
    (by norm_num [tightExampleXMS]) (by norm_num [tightExampleXMS])
    (by norm_num [tightExampleXMS]) (by norm_num [tightExampleXMS])
    (by simp [tightExampleXMS, tightExampleUMS, tightExampleEtaMS])
    (by simp [tightExampleXMS, tightExampleUMS, tightExampleEtaMS]; linarith)
    (by norm_num [tightExampleUMS]) (by dsimp [tightExampleUMS]; positivity), ?_⟩
  intro x' eta' y' u' hfeas'
  rw [heval, tightExample_extensiveObj_eval]
  obtain ⟨hy0, hyL, hyR, hcapL, hcapR, hcostR⟩ := tightExample_feas_bounds hfeas'
  have hx0_nn : 0 ≤ x' .root 0 := hfeas'.2.2.2.1 .root 0
  have huL_nn : 0 ≤ u' .left := hfeas'.2.2.2.2.2 .left (by decide)
  have hlam0 := hlam.1; have h1lam := sub_nonneg.mpr hlam.2
  rw [hy0, hyL, hyR]
  have h0 : 0 ≤ f * x' .root 0 := mul_nonneg hf hx0_nn
  have h1 : f * 1 ≤ f * (x' .root 0 + x' .left 0) := mul_le_mul_of_nonneg_left hcapL hf
  have h2 : f * 3 ≤ f * (x' .root 0 + x' .right 0) := mul_le_mul_of_nonneg_left hcapR hf
  have h3 : 3 * f + 150 * c ≤ eta' .root + u' .left + u' .right := by linarith
  nlinarith

/-- Explicit optimal multistage integer solution for `tightExampleParams`. -/
theorem isMSOptimal_tightExample (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).IsMSOptimal tightExampleXMS
      (tightExampleEtaMS f c) tightExampleY (tightExampleUMS f c) :=
  let h := isMSLPOptimal_tightExample f c lam hf hc hlam
  ⟨h.1, fun _x' eta' y' u' hf' ↦ h.2 _ eta' y' u' hf'⟩

/-- Exact two-stage optimal objective value for `tightExampleParams`:
`z^{TS}_R = 3f + 100c + 50λc`. -/
theorem zTSR_tightExampleParams (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).zTSR = 3 * f + 100 * c + 50 * lam * c := by
  rw [← (isTSOptimal_tightExample f c lam hf hc hlam).extensiveObj_eq_zTSR,
    tightExample_extensiveObj_eval]
  simp [tightExampleXTS, tightExampleEtaTS, tightExampleY, tightExampleUTS]; ring

/-- Exact multistage optimal objective value for `tightExampleParams`:
`z^{MS}_R = 2f + 100c + λf + 50λc`. -/
theorem zMSR_tightExampleParams (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).zMSR = 2 * f + 100 * c + lam * f + 50 * lam * c := by
  rw [← (isMSOptimal_tightExample f c lam hf hc hlam).extensiveObj_eq_zMSR,
    tightExample_extensiveObj_eval]
  simp [tightExampleXMS, tightExampleEtaMS, tightExampleY, tightExampleUMS]; ring

/-- Exact value of multistage stochastic programming for `tightExampleParams`:
`VMS_R = (1 - λ)f`. -/
theorem vmsR_tightExampleParams (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).vmsR = (1 - lam) * f := by
  rw [StochCapacityParams.vmsR_def, zTSR_tightExampleParams, zMSR_tightExampleParams]; ring

private lemma tightExample_sup_pair {a b : TwoStageThreeNode}
    (h : ({a, b} : Finset TwoStageThreeNode).Nonempty) (f' : TwoStageThreeNode → ℝ) :
    ({a, b} : Finset TwoStageThreeNode).sup' h f' = max (f' a) (f' b) :=
  le_antisymm (Finset.sup'_le _ _ fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (Finset.mem_singleton.mp hx) ▸ le_max_right _ _)
    (max_le (Finset.le_sup' f' (by simp)) (Finset.le_sup' f' (by simp)))

private lemma tightExample_sup_ancestors_reqCap (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ((twoStageTwoBranchTree.ancestors .left).sup' (twoStageTwoBranchTree.ancestors_nonempty .left)
      (fun m ↦ (tightExampleParams f c lam hf hc hlam).reqCap m tightExampleY 0) = 1) ∧
    ((twoStageTwoBranchTree.ancestors .right).sup' (twoStageTwoBranchTree.ancestors_nonempty .right)
      (fun m ↦ (tightExampleParams f c lam hf hc hlam).reqCap m tightExampleY 0) = 3) ∧
    ((twoStageTwoBranchTree.ancestors .left).sup' (twoStageTwoBranchTree.ancestors_nonempty .left)
      (fun m ↦ (⌈(tightExampleParams f c lam hf hc hlam).reqCap m tightExampleY 0⌉ : ℝ)) = 1) ∧
    ((twoStageTwoBranchTree.ancestors .right).sup' (twoStageTwoBranchTree.ancestors_nonempty .right)
      (fun m ↦ (⌈(tightExampleParams f c lam hf hc hlam).reqCap m tightExampleY 0⌉ : ℝ)) = 3) ∧
    ((twoStageTwoBranchTree.ancestors .left).sup' (twoStageTwoBranchTree.ancestors_nonempty .left)
      (fun m ↦ (⌈(twoStageTwoBranchTree.stageNodes (twoStageTwoBranchTree.stage m)).sup'
        (twoStageTwoBranchTree.stageNodes_nonempty (twoStageTwoBranchTree.stage m))
        (fun l ↦ (tightExampleParams f c lam hf hc hlam).reqCap l tightExampleY 0)⌉ : ℝ)) = 3) ∧
    ((twoStageTwoBranchTree.ancestors .right).sup' (twoStageTwoBranchTree.ancestors_nonempty .right)
      (fun m ↦ (⌈(twoStageTwoBranchTree.stageNodes (twoStageTwoBranchTree.stage m)).sup'
        (twoStageTwoBranchTree.stageNodes_nonempty (twoStageTwoBranchTree.stage m))
        (fun l ↦ (tightExampleParams f c lam hf hc hlam).reqCap l tightExampleY 0)⌉ : ℝ)) =
      3) := by
  let P := tightExampleParams f c lam hf hc hlam
  have hr0 : P.reqCap .root tightExampleY 0 = 0 := by
    simp [P, StochCapacityParams.reqCap_def, tightExampleY, tightExampleParams]
  have hrL : P.reqCap .left tightExampleY 0 = 1 := by
    simp only [P, StochCapacityParams.reqCap_def, tightExampleY, Fin.sum_univ_one]
    have hu : P.unitCap (twoStageTwoBranchTree.stage .left) 0 = 50 := rfl; rw [hu]; norm_num
  have hrR : P.reqCap .right tightExampleY 0 = 3 := by
    simp only [P, StochCapacityParams.reqCap_def, tightExampleY, Fin.sum_univ_one]
    have hu : P.unitCap (twoStageTwoBranchTree.stage .right) 0 = 50 := rfl; rw [hu]; norm_num
  dsimp only [P] at hr0 hrL hrR
  have hst0 : twoStageTwoBranchTree.stage .root = ⟨0, by decide⟩ := rfl
  have hstL : twoStageTwoBranchTree.stage .left = ⟨1, by decide⟩ := rfl
  have hstR : twoStageTwoBranchTree.stage .right = ⟨1, by decide⟩ := rfl
  have hs0 : twoStageTwoBranchTree.stageNodes ⟨0, by decide⟩ = {.root} :=
    twoStageTwoBranchTree.stageNodes_zero
  have hs1 : twoStageTwoBranchTree.stageNodes ⟨1, by decide⟩ = {.left, .right} :=
    tightExample_stageNodes_one
  have hL : ∀ f' : TwoStageThreeNode → ℝ,
      (twoStageTwoBranchTree.ancestors .left).sup'
        (twoStageTwoBranchTree.ancestors_nonempty .left) f' = max (f' .left) (f' .root) :=
    fun f' ↦ by
      rw [Finset.sup'_congr ⟨.left, by simp⟩ tightExample_ancestors_left (fun _ _ ↦ rfl),
        tightExample_sup_pair]
  have hR : ∀ f' : TwoStageThreeNode → ℝ,
      (twoStageTwoBranchTree.ancestors .right).sup'
        (twoStageTwoBranchTree.ancestors_nonempty .right) f' = max (f' .right) (f' .root) :=
    fun f' ↦ by
      rw [Finset.sup'_congr ⟨.right, by simp⟩ tightExample_ancestors_right (fun _ _ ↦ rfl),
        tightExample_sup_pair]
  have hS1 : ∀ f' : TwoStageThreeNode → ℝ,
      ({.left, .right} : Finset TwoStageThreeNode).sup' ⟨.left, by simp⟩ f' =
        max (f' .left) (f' .right) := fun f' ↦ tightExample_sup_pair _ f'
  simp_rw [hL, hR, hst0, hstL, hstR, hs0, hs1]
  simp only [Finset.sup'_singleton, hS1, hr0, hrL, hrR]; norm_num

private lemma tightExample_sup_children_root (g : TwoStageThreeNode → ℝ) :
    (twoStageTwoBranchTree.children .root).sup'
      (twoStageTwoBranchTree.children_nonempty_of_lt (by decide)) g = max (g .left) (g .right) := by
  have hch : twoStageTwoBranchTree.children .root = {.left, .right} :=
    twoStageTwoBranchTree_children_root
  rw [Finset.sup'_congr ⟨.left, by simp⟩ hch (fun _ _ ↦ rfl), tightExample_sup_pair]

private lemma tightExample_attach_nonLeaves (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (g : TwoStageThreeNode → ℝ) :
    (∑ n ∈ twoStageTwoBranchTree.nonLeaves.attach,
      twoStageTwoBranchTree.prob n.val * (tightExampleParams f c lam hf hc hlam).lam
        ⟨(twoStageTwoBranchTree.stage n.val).val + 1,
          twoStageTwoBranchTree.mem_nonLeaves_iff.mp n.prop⟩ * g n.val) = lam * g .root := by
  have hatt : twoStageTwoBranchTree.nonLeaves.attach =
      {⟨.root, by simp [tightExample_nonLeaves]⟩} := by
    ext ⟨x, hx⟩; cases x <;> simp [tightExample_nonLeaves] at hx ⊢
  rw [hatt, Finset.sum_singleton]
  have hp : twoStageTwoBranchTree.prob .root = 1 := rfl
  have hl : (tightExampleParams f c lam hf hc hlam).lam
      ⟨(twoStageTwoBranchTree.stage .root).val + 1,
        twoStageTwoBranchTree.mem_nonLeaves_iff.mp (by simp [tightExample_nonLeaves])⟩ = lam := rfl
  rw [hp, hl, one_mul]

private lemma tightExample_nodeStageCost_left {f c lam : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {x : TwoStageThreeNode → Fin 1 → ℝ} (v : ℝ)
    (hx : ∑ m ∈ twoStageTwoBranchTree.ancestors .left, x m 0 = v) :
    (tightExampleParams f c lam hf hc hlam).nodeStageCost x tightExampleY .left =
      f * v + 50 * c := by
  let P := tightExampleParams f c lam hf hc hlam
  have hm : P.maintCost (twoStageTwoBranchTree.stage .left) 0 = f := rfl
  have ho : P.opCost (twoStageTwoBranchTree.stage .left) 0 0 = c := rfl
  rw [StochCapacityParams.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    hx, hm, ho]; simp [tightExampleY]; ring

private lemma tightExample_nodeStageCost_right {f c lam : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {x : TwoStageThreeNode → Fin 1 → ℝ} (v : ℝ)
    (hx : ∑ m ∈ twoStageTwoBranchTree.ancestors .right, x m 0 = v) :
    (tightExampleParams f c lam hf hc hlam).nodeStageCost x tightExampleY .right =
      f * v + 150 * c := by
  let P := tightExampleParams f c lam hf hc hlam
  have hm : P.maintCost (twoStageTwoBranchTree.stage .right) 0 = f := rfl
  have ho : P.opCost (twoStageTwoBranchTree.stage .right) 0 0 = c := rfl
  rw [StochCapacityParams.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    hx, hm, ho]; simp [tightExampleY]; ring

/-- Tightness of the `VMS_R` lower bound on `tightExampleParams`:
`vmsRLB(y*, u*) = (1 - λ)f = vmsR`. -/
theorem vmsRLB_tightExampleParams (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).vmsRLB tightExampleY (tightExampleUTS c) =
      (1 - lam) * f := by
  let P := tightExampleParams f c lam hf hc hlam
  obtain ⟨_, _, hmL, hmR, htL, htR⟩ := tightExample_sup_ancestors_reqCap f c lam hf hc hlam
  have hetaMS : P.etaMSConstruct tightExampleY (tightExampleUTS c) .root = 3 * f + 50 * c := by
    change (if hn : (twoStageTwoBranchTree.stage .root).val + 1 < 2 then _ else 0) = _
    rw [dite_eq_left (by decide : (twoStageTwoBranchTree.stage .root).val + 1 < 2),
      tightExample_sup_children_root, tightExample_nodeStageCost_left hf hc hlam 1
        (by rw [P.sum_ancestors_xMSConstruct]; exact hmL),
      tightExample_nodeStageCost_right hf hc hlam 3
        (by rw [P.sum_ancestors_xMSConstruct]; exact hmR)]
    simp only [tightExampleUTS, sub_zero]; rw [max_eq_right (by linarith)]; ring
  have hetaTS : P.etaTSConstruct tightExampleY (tightExampleUTS c) .root = 3 * f + 50 * c := by
    change (if hn : (twoStageTwoBranchTree.stage .root).val + 1 < 2 then _ else 0) = _
    rw [dite_eq_left (by decide : (twoStageTwoBranchTree.stage .root).val + 1 < 2),
      tightExample_sup_children_root, tightExample_nodeStageCost_left hf hc hlam 3
        (by rw [P.sum_ancestors_xTSConstruct]; exact htL),
      tightExample_nodeStageCost_right hf hc hlam 3
        (by rw [P.sum_ancestors_xTSConstruct]; exact htR)]
    simp only [tightExampleUTS, sub_zero]
    rw [show f * 3 + 150 * c - 100 * c = f * 3 + 50 * c by ring, max_self]; ring
  have hnonroot : Finset.univ.filter (fun n : TwoStageThreeNode ↦
      (twoStageTwoBranchTree.stage n).val ≠ 0) = {.left, .right} := by
    ext n
    have hst0 : twoStageTwoBranchTree.stage .root = ⟨0, by decide⟩ := rfl
    have hstL : twoStageTwoBranchTree.stage .left = ⟨1, by decide⟩ := rfl
    have hstR : twoStageTwoBranchTree.stage .right = ⟨1, by decide⟩ := rfl
    cases n <;> simp [hst0, hstL, hstR]
  rw [P.vmsRLB_def, hnonroot, Finset.sum_pair (by decide),
    tightExample_attach_nonLeaves f c lam hf hc hlam
      (fun n ↦ P.etaTSConstruct tightExampleY (tightExampleUTS c) n -
        P.etaMSConstruct tightExampleY (tightExampleUTS c) n),
    hetaTS, hetaMS, sub_self, mul_zero, add_zero]
  simp only [Fin.sum_univ_one]; dsimp only [P]; rw [htL, htR, hmL, hmR]
  have hpL : twoStageTwoBranchTree.prob .left = 1 / 2 := rfl
  have hpR : twoStageTwoBranchTree.prob .right = 1 / 2 := rfl
  have hlamL : P.lam (twoStageTwoBranchTree.stage .left) = lam := rfl
  have hlamR : P.lam (twoStageTwoBranchTree.stage .right) = lam := rfl
  have hmL' : P.maintCost (twoStageTwoBranchTree.stage .left) 0 = f := rfl
  have hmR' : P.maintCost (twoStageTwoBranchTree.stage .right) 0 = f := rfl
  rw [hpL, hpR, hlamL, hlamR, hmL', hmR']; ring

/-- Analytical upper bound on `tightExampleParams`: `vmsRUB(y^{MSLP}, u^{MSLP}) = (1 + λ)f`. -/
theorem vmsRUB_tightExampleParams (f c lam : ℝ) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (tightExampleParams f c lam hf hc hlam).vmsRUB tightExampleY (tightExampleUMS f c) =
      (1 + lam) * f := by
  let P := tightExampleParams f c lam hf hc hlam
  obtain ⟨hlpL, hlpR, _, _, htL, htR⟩ := tightExample_sup_ancestors_reqCap f c lam hf hc hlam
  have hetaTS : P.etaTSConstruct tightExampleY (tightExampleUMS f c) .root = 3 * f + 50 * c := by
    change (if hn : (twoStageTwoBranchTree.stage .root).val + 1 < 2 then _ else 0) = _
    rw [dite_eq_left (by decide : (twoStageTwoBranchTree.stage .root).val + 1 < 2),
      tightExample_sup_children_root, tightExample_nodeStageCost_left hf hc hlam 3
        (by rw [P.sum_ancestors_xTSConstruct]; exact htL),
      tightExample_nodeStageCost_right hf hc hlam 3
        (by rw [P.sum_ancestors_xTSConstruct]; exact htR)]
    simp only [tightExampleUMS, sub_zero]; rw [max_eq_left (by linarith)]; ring
  have hetaMSLP : P.etaMSLPConstruct tightExampleY (tightExampleUMS f c) .root = f + 50 * c := by
    change (if hn : (twoStageTwoBranchTree.stage .root).val + 1 < 2 then _ else 0) = _
    rw [dite_eq_left (by decide : (twoStageTwoBranchTree.stage .root).val + 1 < 2),
      tightExample_sup_children_root, tightExample_nodeStageCost_left hf hc hlam 1
        (by rw [P.sum_ancestors_xMSLPConstruct]; exact hlpL),
      tightExample_nodeStageCost_right hf hc hlam 3
        (by rw [P.sum_ancestors_xMSLPConstruct]; exact hlpR)]
    simp only [tightExampleUMS, sub_zero]
    rw [show f * 3 + 150 * c - (2 * f + 100 * c) = f * 1 + 50 * c by ring, max_self]; ring
  have hroot : ∑ i : Fin 1, P.maintCost (twoStageTwoBranchTree.stage twoStageTwoBranchTree.root) i *
      ((⌈P.reqCap twoStageTwoBranchTree.root tightExampleY i⌉ : ℝ) -
        P.reqCap twoStageTwoBranchTree.root tightExampleY i) = 0 := by
    have hrt : twoStageTwoBranchTree.root = .root := rfl
    simp [P, hrt, StochCapacityParams.reqCap_def, tightExampleY, tightExampleParams]
  have hnonroot : Finset.univ.filter (fun n : TwoStageThreeNode ↦
      (twoStageTwoBranchTree.stage n).val ≠ 0) = {.left, .right} := by
    ext n
    have hst0 : twoStageTwoBranchTree.stage .root = ⟨0, by decide⟩ := rfl
    have hstL : twoStageTwoBranchTree.stage .left = ⟨1, by decide⟩ := rfl
    have hstR : twoStageTwoBranchTree.stage .right = ⟨1, by decide⟩ := rfl
    cases n <;> simp [hst0, hstL, hstR]
  rw [P.vmsRUB_def, hroot, zero_add, hnonroot, Finset.sum_pair (by decide),
    tightExample_attach_nonLeaves f c lam hf hc hlam
      (fun n ↦ P.etaTSConstruct tightExampleY (tightExampleUMS f c) n -
        P.etaMSLPConstruct tightExampleY (tightExampleUMS f c) n),
    hetaTS, hetaMSLP]
  simp only [Fin.sum_univ_one]; dsimp only [P]; rw [htL, htR, hlpL, hlpR]
  have hpL : twoStageTwoBranchTree.prob .left = 1 / 2 := rfl
  have hpR : twoStageTwoBranchTree.prob .right = 1 / 2 := rfl
  have hlamL : P.lam (twoStageTwoBranchTree.stage .left) = lam := rfl
  have hlamR : P.lam (twoStageTwoBranchTree.stage .right) = lam := rfl
  have hmL' : P.maintCost (twoStageTwoBranchTree.stage .left) 0 = f := rfl
  have hmR' : P.maintCost (twoStageTwoBranchTree.stage .right) 0 = f := rfl
  rw [hpL, hpR, hlamL, hlamR, hmL', hmR']; ring

/-! ### Section 3.4: General guidelines on model choices and Example 2 -/

/-- Model-selection recommendation produced by comparing relative `VMS_R` bounds against user
thresholds `δ₁` and `δ₂`. -/
inductive ModelRecommendation
  | solveMultistage | useTwoStage | inconclusive deriving DecidableEq, Repr

/-- Decision rule selecting between solving the multistage model, adopting the two-stage solution,
or returning `inconclusive`. -/
noncomputable def recommendModel (zTS vmsLB vmsUB δ₁ δ₂ : ℝ) : ModelRecommendation :=
  if vmsLB / zTS > δ₁ then .solveMultistage
  else if vmsUB / zTS < δ₂ then .useTwoStage else .inconclusive

/-- Unfolding formula for `recommendModel`. -/
lemma recommendModel_def (zTS vmsLB vmsUB δ₁ δ₂ : ℝ) :
    recommendModel zTS vmsLB vmsUB δ₁ δ₂ = if vmsLB / zTS > δ₁ then .solveMultistage
      else if vmsUB / zTS < δ₂ then .useTwoStage else .inconclusive := rfl

/-- Relative optimality guarantee for `.solveMultistage`: whenever `recommendModel` returns
`.solveMultistage` from a valid lower bound `vmsLB ≤ P.vmsR` and `0 < P.zTSR`, solving the
multistage model improves upon the two-stage cost by more than `δ₁` (`P.zMSR < (1 - δ₁) * P.zTSR`).
-/
theorem vmsR_div_zTSR_gt_of_solveMultistage {T M N : ℕ} {V : Type*} [Fintype V]
    {tree : ScenarioTree T V} {P : StochCapacityParams T M N tree} {vmsLB vmsUB δ₁ δ₂ : ℝ}
    (hz : 0 < P.zTSR) (hlb : vmsLB ≤ P.vmsR)
    (hrec : recommendModel P.zTSR vmsLB vmsUB δ₁ δ₂ = .solveMultistage) :
    δ₁ < P.vmsR / P.zTSR ∧ P.zMSR < (1 - δ₁) * P.zTSR := by
  rw [recommendModel_def] at hrec; split_ifs at hrec with h1
  have hrel : δ₁ < P.vmsR / P.zTSR := lt_of_lt_of_le h1 (div_le_div_of_nonneg_right hlb hz.le)
  have hmul : δ₁ * P.zTSR < P.vmsR := (lt_div_iff₀ hz).mp hrel
  rw [StochCapacityParams.vmsR_def] at hmul; exact ⟨hrel, by linarith⟩

/-- Relative optimality guarantee for `.useTwoStage`: whenever `recommendModel` returns
`.useTwoStage` from a valid upper bound `P.vmsR ≤ vmsUB` and `0 < P.zTSR`, the relative gap of
the two-stage model is strictly below `δ₂` (`(1 - δ₂) * P.zTSR < P.zMSR`). -/
theorem vmsR_div_zTSR_lt_of_useTwoStage {T M N : ℕ} {V : Type*} [Fintype V]
    {tree : ScenarioTree T V} {P : StochCapacityParams T M N tree} {vmsLB vmsUB δ₁ δ₂ : ℝ}
    (hz : 0 < P.zTSR) (hub : P.vmsR ≤ vmsUB)
    (hrec : recommendModel P.zTSR vmsLB vmsUB δ₁ δ₂ = .useTwoStage) :
    P.vmsR / P.zTSR < δ₂ ∧ (1 - δ₂) * P.zTSR < P.zMSR := by
  rw [recommendModel_def] at hrec; split_ifs at hrec with h1 h2
  have hrel : P.vmsR / P.zTSR < δ₂ := lt_of_le_of_lt (div_le_div_of_nonneg_right hub hz.le) h2
  have hmul : P.vmsR < δ₂ * P.zTSR := (div_lt_iff₀ hz).mp hrel
  rw [StochCapacityParams.vmsR_def] at hmul; exact ⟨hrel, by linarith⟩

/-- High maintenance cost regime (`f = 1000`) on `tightExampleParams`: `recommendModel` recommends
`.solveMultistage`. -/
theorem recommendModel_tightExample_high :
    let P := tightExampleParams 1000 10 (1 / 2) (by norm_num) (by norm_num)
      (by constructor <;> norm_num)
    P.zTSR = 4250 ∧ P.vmsRLB tightExampleY (tightExampleUTS 10) = 500 ∧
      (500 : ℝ) / 4250 > 1 / 10 ∧
      recommendModel P.zTSR (P.vmsRLB tightExampleY (tightExampleUTS 10))
        (P.vmsRUB tightExampleY (tightExampleUMS 1000 10)) (1 / 10) (3 / 10) =
        .solveMultistage := by
  intro P
  have hz : P.zTSR = 4250 := by rw [zTSR_tightExampleParams]; norm_num
  have hlb : P.vmsRLB tightExampleY (tightExampleUTS 10) = 500 := by
    rw [vmsRLB_tightExampleParams]; norm_num
  have hgt : (500 : ℝ) / 4250 > 1 / 10 := by norm_num
  refine ⟨hz, hlb, hgt, ?_⟩; rw [recommendModel_def, hz, hlb, ite_eq_left hgt]

/-- Low maintenance cost regime (`f = 100`) on `tightExampleParams`: `recommendModel` recommends
`.useTwoStage`. -/
theorem recommendModel_tightExample_low :
    let P := tightExampleParams 100 10 (1 / 2) (by norm_num) (by norm_num)
      (by constructor <;> norm_num)
    P.zTSR = 1550 ∧ P.vmsRLB tightExampleY (tightExampleUTS 10) = 50 ∧
      P.vmsRUB tightExampleY (tightExampleUMS 100 10) = 150 ∧
      (50 : ℝ) / 1550 < 1 / 10 ∧ (150 : ℝ) / 1550 < 3 / 10 ∧
      recommendModel P.zTSR (P.vmsRLB tightExampleY (tightExampleUTS 10))
        (P.vmsRUB tightExampleY (tightExampleUMS 100 10)) (1 / 10) (3 / 10) = .useTwoStage := by
  intro P
  have hz : P.zTSR = 1550 := by rw [zTSR_tightExampleParams]; norm_num
  have hlb : P.vmsRLB tightExampleY (tightExampleUTS 10) = 50 := by
    rw [vmsRLB_tightExampleParams]; norm_num
  have hub : P.vmsRUB tightExampleY (tightExampleUMS 100 10) = 150 := by
    rw [vmsRUB_tightExampleParams]; norm_num
  have h1 : (50 : ℝ) / 1550 < 1 / 10 := by norm_num
  have h2 : (150 : ℝ) / 1550 < 3 / 10 := by norm_num
  refine ⟨hz, hlb, hub, h1, h2, ?_⟩
  rw [recommendModel_def, hz, hlb, hub, ite_eq_right (not_lt.mpr h1.le), ite_eq_left h2]

end Papers.arxiv_2411_01370
