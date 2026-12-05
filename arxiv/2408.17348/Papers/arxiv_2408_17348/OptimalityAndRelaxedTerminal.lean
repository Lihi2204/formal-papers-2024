module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Heinlein, Sankaranarayanan
   Subramanian, Sergio Lucia, "Robust Model Predictive Control Exploiting Monotonicity
   Properties", arXiv:2408.17348 (v1), https://arxiv.org/abs/2408.17348, DOI:
   https://doi.org/10.1109/TAC.2025.3558137. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17348.RecursiveFeasibility

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Global Minimizer Attainment, Optimal MPC Invariance, and Relaxed-Terminal MPC

Formalizes three core results of Sections III and IV-A of Heinlein, Subramanian, and Lucia
(`arXiv:2408.17348v1`):

## Main declarations

1. **Weierstrass global minimizer attainment (Section III/IV-A, eqs. (4), (8))**:
   `Papers.arxiv_2408_17348.exists_optimal_mixedMonotoneMPCSol_of_isCompact`,
   `Papers.arxiv_2408_17348.exists_optimal_mixedMonotoneMPCSol_of_isCompact_fin1`, and
   `Papers.arxiv_2408_17348.exists_optimal_mixedMonotoneMPCSol_of_isCompact_terminalPart`.
2. **Closed-loop invariance of the optimal MPC control law**:
   `Papers.arxiv_2408_17348.closedLoopOptimalMPCLaw_invariant` and
   `Papers.arxiv_2408_17348.exists_closedLoopOptimalMPCLaw_invariant_of_isCompact`.
3. **Relaxed-terminal partitioned mixed-monotone MPC (`\label{eq:RCIS_relax}`, eq. (6))**:
   `Papers.arxiv_2408_17348.relaxedTerminalMixedMonotoneMPC_step_feasible`,
   `Papers.arxiv_2408_17348.relaxedTerminalMixedMonotoneMPC_closedLoop_invariant`, and
   `Papers.arxiv_2408_17348.exists_fin1_relaxedTerminalMPC_feasible_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.17348v1`):
- Optimization problems `\label{eq:Closed_Loop}` and `\label{eq:Closed_Loop_Tube}`: Section 1 below.
- Closed-loop control laws `π_N^{CL}` / `π_N^{CL_d}` (lines 1020 and 1145): Section 2 below.
- Relaxed terminal constraint `\label{eq:RCIS_relax}` (lines 1010–1014): Section 3 below.

## Formalization Notes

In lines 1020 and 1145 of `arXiv:2408.17348v1`, the optimal control law is printed as `u_0^{0*}`;
since subregion indices are 1-based (`s ∈ {1, ..., μ_s}`), the initial control input is
`u 0 (sFirst μ_s)`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_17348

open Dynamics

/-! ### 1. Weierstrass Global Minimizer Attainment (Section III/IV-A, eqs. (4), (8)) -/

section GlobalOptimality

private lemma isCompact_sep_le {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Preorder β] [OrderClosedTopology β] {s : Set α} (hs : IsCompact s)
    {f g : α → β} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    IsCompact { x ∈ s | f x ≤ g x } := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hcl : IsClosed { y : s | s.domRestrict f y ≤ s.domRestrict g y } :=
    isClosed_le hf.domRestrict hg.domRestrict
  have heq : Subtype.val '' { y : s | s.domRestrict f y ≤ s.domRestrict g y } =
      { x ∈ s | f x ≤ g x } := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, hle⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, hle⟩⟩
  exact heq ▸ hcl.isCompact.image continuous_subtype_val

private lemma isClosed_forall {α : Type*} [TopologicalSpace α] {ι : Type*}
    {P : ι → α → Prop} (hP : ∀ i, IsClosed { x | P i x }) :
    IsClosed { x | ∀ i, P i x } := by
  have heq : ⋂ i, { x | P i x } = { x | ∀ i, P i x } := by ext x; simp
  exact heq ▸ isClosed_iInter hP

private lemma isClosed_forall₂ {α : Type*} [TopologicalSpace α] {ι₁ ι₂ : Type*}
    {P : ι₁ → ι₂ → α → Prop} (hP : ∀ i j, IsClosed { x | P i j x }) :
    IsClosed { x | ∀ i j, P i j x } :=
  isClosed_forall fun i ↦ isClosed_forall fun j ↦ hP i j

private lemma isCompact_sep_forall {α : Type*} [TopologicalSpace α] [T2Space α] {ι : Type*}
    {s : Set α} (hs : IsCompact s) {P : ι → α → Prop}
    (hP : ∀ i, IsCompact { x ∈ s | P i x }) :
    IsCompact { x ∈ s | ∀ i, P i x } := by
  have heq : s ∩ ⋂ i, { x ∈ s | P i x } = { x ∈ s | ∀ i, P i x } := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxs, hxi⟩ ↦ ⟨hxs, fun i ↦ (hxi i).2⟩, fun ⟨hxs, hxi⟩ ↦ ⟨hxs, fun i ↦ ⟨hxs, hxi i⟩⟩⟩
  exact heq ▸ hs.inter_right (isClosed_iInter fun i ↦ (hP i).isClosed)

private lemma isCompact_sep_forall₂ {α : Type*} [TopologicalSpace α] [T2Space α]
    {ι₁ ι₂ : Type*} {s : Set α} (hs : IsCompact s) {P : ι₁ → ι₂ → α → Prop}
    (hP : ∀ i j, IsCompact { x ∈ s | P i j x }) :
    IsCompact { x ∈ s | ∀ i j, P i j x } :=
  isCompact_sep_forall hs fun i ↦ isCompact_sep_forall hs fun j ↦ hP i j

/-- Weierstrass global minimizer attainment for partitioned closed-loop mixed-monotone MPC: when
`𝕌` is compact, `h` and `J` are
continuous, terminal subbox corners remain within the outer terminal box, and the feasible set is
nonempty, there exists a feasible trajectory minimizing `J`. -/
theorem exists_optimal_mixedMonotoneMPCSol_of_isCompact
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ}
    {x₀ : Fin n_x → ℝ}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h) (hp : pMin ≤ pMax)
    (h𝕌 : IsCompact 𝕌) (hh_cont : Continuous h)
    (hJ : Continuous (fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ J q.1 q.2.1 q.2.2))
    (hterm_corners : ∀ xMinus xPlus u,
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u →
        ∀ s : Fin μ_s,
          xMinus (Fin.last N) s ∈
            Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)) ∧
          xPlus (Fin.last N) s ∈
            Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)))
    (hfeas : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u) :
    ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
        h J x₀ xMinus xPlus u := by
  let Bx : Set (Fin n_x → ℝ) := Set.Icc (xMin ⊓ xRCISMin) (xMax ⊔ xRCISMax)
  have hsub_x : Set.Icc xMin xMax ⊆ Bx := fun _ hy ↦
    ⟨inf_le_of_left_le hy.1, le_sup_of_le_left hy.2⟩
  have hsub_rcis : Set.Icc xRCISMin xRCISMax ⊆ Bx := fun _ hy ↦
    ⟨inf_le_of_right_le hy.1, le_sup_of_le_right hy.2⟩
  let Kbig : Set ((Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin N → Fin μ_s → (Fin n_u → ℝ))) :=
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Bx) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Bx) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ 𝕌)
  have hKbig : IsCompact Kbig :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ h𝕌))
  let K0 : Set ((Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin N → Fin μ_s → (Fin n_u → ℝ))) :=
    Kbig ∩
      ({ q | ∀ (k : Fin N) (s : Fin μ_s),
        q.1 k.castSucc s ∈ Set.Icc xMin xMax ∧ q.2.1 k.castSucc s ∈ Set.Icc xMin xMax } ∩
      { q | ∀ s : Fin μ_s,
        q.1 (Fin.last N) s ∈ Set.Icc xRCISMin xRCISMax ∧
        q.2.1 (Fin.last N) s ∈ Set.Icc xRCISMin xRCISMax })
  have hK0 : IsCompact K0 := by
    refine hKbig.inter_right (IsClosed.inter ?_ ?_)
    · refine isClosed_forall₂ fun k s ↦ IsClosed.and ?_ ?_
      · exact isClosed_Icc.preimage (by fun_prop : Continuous fun q :
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.1 k.castSucc s)
      · exact isClosed_Icc.preimage (by fun_prop : Continuous fun q :
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.2.1 k.castSucc s)
    · refine isClosed_forall fun s ↦ IsClosed.and ?_ ?_
      · exact isClosed_Icc.preimage (by fun_prop : Continuous fun q :
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.1 (Fin.last N) s)
      · exact isClosed_Icc.preimage (by fun_prop : Continuous fun q :
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.2.1 (Fin.last N) s)
  have hK0_mem : ∀ q ∈ K0,
      (∀ (k : Fin N) (s : Fin μ_s),
        q.1 k.castSucc s ∈ Set.Icc xMin xMax ∧ q.2.1 k.castSucc s ∈ Set.Icc xMin xMax) ∧
      (∀ s : Fin μ_s,
        q.1 (Fin.last N) s ∈ Set.Icc xRCISMin xRCISMax ∧
        q.2.1 (Fin.last N) s ∈ Set.Icc xRCISMin xRCISMax) ∧
      (∀ (k : Fin N) (s : Fin μ_s), q.2.2 k s ∈ 𝕌) := by
    intro q hq
    exact ⟨hq.2.1, hq.2.2, fun k s ↦ hq.1.2.2 k (Set.mem_univ k) s (Set.mem_univ s)⟩
  let F : Set ((Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin N → Fin μ_s → (Fin n_u → ℝ))) :=
    { q | IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h
      x₀ q.1 q.2.1 q.2.2 }
  have hF_sub_K0 : F ⊆ K0 := by
    intro q hq
    change IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h
      x₀ q.1 q.2.1 q.2.2 at hq
    have htc := hterm_corners q.1 q.2.1 q.2.2 hq
    rw [isMixedMonotoneMPCFeasible_iff, isMixedMonotoneMPCFeasibleOn_iff] at hq
    rcases hq with ⟨_, _, _, _, hstate, hu, hterm, _, hpart⟩
    have hstage : ∀ (k : Fin N) (s : Fin μ_s),
        q.1 k.castSucc s ∈ Set.Icc xMin xMax ∧ q.2.1 k.castSucc s ∈ Set.Icc xMin xMax := by
      intro k s
      have hle := hh.sub_le (hpart k) s
      have hsub := (hh.subbox_subset_outer (hpart k) s).trans (hstate k)
      exact ⟨hsub (Set.left_mem_Icc.mpr hle), hsub (Set.right_mem_Icc.mpr hle)⟩
    have hlast : ∀ s : Fin μ_s,
        q.1 (Fin.last N) s ∈ Set.Icc xRCISMin xRCISMax ∧
        q.2.1 (Fin.last N) s ∈ Set.Icc xRCISMin xRCISMax := by
      intro s
      exact ⟨hterm (htc s).1, hterm (htc s).2⟩
    refine ⟨⟨fun t _ s _ ↦ ?_, fun t _ s _ ↦ ?_, fun k _ s _ ↦ hu k s⟩, hstage, hlast⟩
    · refine Fin.lastCases ?_ (fun k ↦ ?_) t
      · exact hsub_rcis (hlast s).1
      · exact hsub_x (hstage k s).1
    · refine Fin.lastCases ?_ (fun k ↦ ?_) t
      · exact hsub_rcis (hlast s).2
      · exact hsub_x (hstage k s).2
  have hF_eq : F =
      K0 ∩
        ({ q | ∀ s, q.1 0 s = x₀ } ∩
        ({ q | ∀ s, q.2.1 0 s = x₀ } ∩
        ({ q | ∀ (k : Fin N) (s : Fin μ_s),
            d (q.2.1 k.castSucc s) pMax (q.2.2 k s) (q.1 k.castSucc s) pMin ≤
              q.2.1 k.succ (sLast μ_s) } ∩
        ({ q | ∀ (k : Fin N) (s : Fin μ_s),
            q.1 k.succ (sFirst μ_s) ≤
              d (q.1 k.castSucc s) pMin (q.2.2 k s) (q.2.1 k.castSucc s) pMax } ∩
        ({ q | ∀ s, q.2.2 0 (sFirst μ_s) = q.2.2 0 s } ∩
        { q | ∀ k : Fin N, h (fun s ↦ (q.1 k.castSucc s, q.2.1 k.castSucc s)) ≤ 0 }))))) := by
    ext q
    constructor
    · intro hq
      have hq0 := hF_sub_K0 hq
      change IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h
        x₀ q.1 q.2.1 q.2.2 at hq
      rw [isMixedMonotoneMPCFeasible_iff, isMixedMonotoneMPCFeasibleOn_iff] at hq
      rcases hq with ⟨hx0m, hx0p, hub, hlb, _, _, _, hu0, hpart⟩
      exact ⟨hq0, hx0m, hx0p, hub, hlb, hu0, hpart⟩
    · rintro ⟨hq0, hx0m, hx0p, hub, hlb, hu0, hpart⟩
      obtain ⟨hstage, hlast, hu⟩ := hK0_mem q hq0
      change IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h
        x₀ q.1 q.2.1 q.2.2
      rw [isMixedMonotoneMPCFeasible_iff, isMixedMonotoneMPCFeasibleOn_iff]
      refine ⟨hx0m, hx0p, hub, hlb, fun k _ hy ↦ ?_, hu, fun _ hy ↦ ?_, hu0, hpart⟩
      · exact ⟨(hstage k (sFirst μ_s)).1.1.trans hy.1, hy.2.trans (hstage k (sLast μ_s)).2.2⟩
      · exact ⟨(hlast (sFirst μ_s)).1.1.trans hy.1, hy.2.trans (hlast (sLast μ_s)).2.2⟩
  have hF_compact : IsCompact F := by
    rw [hF_eq]
    have hcl_x0m : IsClosed { q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin N → Fin μ_s → (Fin n_u → ℝ)) | ∀ s, q.1 0 s = x₀ } :=
      isClosed_forall fun s ↦ isClosed_eq
        (by fun_prop : Continuous fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.1 0 s)
        continuous_const
    have hcl_x0p : IsClosed { q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin N → Fin μ_s → (Fin n_u → ℝ)) | ∀ s, q.2.1 0 s = x₀ } :=
      isClosed_forall fun s ↦ isClosed_eq
        (by fun_prop : Continuous fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.2.1 0 s)
        continuous_const
    have hcl_u0 : IsClosed { q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin N → Fin μ_s → (Fin n_u → ℝ)) | ∀ s, q.2.2 0 (sFirst μ_s) = q.2.2 0 s } :=
      isClosed_forall fun s ↦ isClosed_eq
        (by fun_prop : Continuous fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.2.2 0 (sFirst μ_s))
        (by fun_prop : Continuous fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
          (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ q.2.2 0 s)
    have hcl_part : IsClosed { q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
        (Fin N → Fin μ_s → (Fin n_u → ℝ)) |
        ∀ k : Fin N, h (fun s ↦ (q.1 k.castSucc s, q.2.1 k.castSucc s)) ≤ 0 } :=
      isClosed_forall fun k ↦ isClosed_le
        (hh_cont.comp (continuous_pi fun s ↦
          (by fun_prop : Continuous fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
            (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
            (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦
            (q.1 k.castSucc s, q.2.1 k.castSucc s))))
        continuous_const
    have hcomp_ub : IsCompact { q ∈ K0 | ∀ (k : Fin N) (s : Fin μ_s),
        d (q.2.1 k.castSucc s) pMax (q.2.2 k s) (q.1 k.castSucc s) pMin ≤
          q.2.1 k.succ (sLast μ_s) } := by
      refine isCompact_sep_forall₂ hK0 fun k s ↦ isCompact_sep_le hK0 ?_ (by fun_prop)
      refine hd.continuousOn.comp
        (by fun_prop : Continuous (fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
            (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
            (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦
          (q.2.1 k.castSucc s, pMax, q.2.2 k s, q.1 k.castSucc s, pMin))).continuousOn ?_
      intro q hq
      obtain ⟨hstage, _, hu⟩ := hK0_mem q hq
      exact ⟨(hstage k s).2, Set.right_mem_Icc.mpr hp, hu k s, (hstage k s).1,
        Set.left_mem_Icc.mpr hp⟩
    have hcomp_lb : IsCompact { q ∈ K0 | ∀ (k : Fin N) (s : Fin μ_s),
        q.1 k.succ (sFirst μ_s) ≤
          d (q.1 k.castSucc s) pMin (q.2.2 k s) (q.2.1 k.castSucc s) pMax } := by
      refine isCompact_sep_forall₂ hK0 fun k s ↦ isCompact_sep_le hK0 (by fun_prop) ?_
      refine hd.continuousOn.comp
        (by fun_prop : Continuous (fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
            (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
            (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦
          (q.1 k.castSucc s, pMin, q.2.2 k s, q.2.1 k.castSucc s, pMax))).continuousOn ?_
      intro q hq
      obtain ⟨hstage, _, hu⟩ := hK0_mem q hq
      exact ⟨(hstage k s).1, Set.left_mem_Icc.mpr hp, hu k s, (hstage k s).2,
        Set.right_mem_Icc.mpr hp⟩
    have hK0_ub : K0 ∩ { q | ∀ (k : Fin N) (s : Fin μ_s),
        d (q.2.1 k.castSucc s) pMax (q.2.2 k s) (q.1 k.castSucc s) pMin ≤
          q.2.1 k.succ (sLast μ_s) } =
        { q ∈ K0 | ∀ (k : Fin N) (s : Fin μ_s),
          d (q.2.1 k.castSucc s) pMax (q.2.2 k s) (q.1 k.castSucc s) pMin ≤
            q.2.1 k.succ (sLast μ_s) } := rfl
    have hK0_lb : K0 ∩ { q | ∀ (k : Fin N) (s : Fin μ_s),
        q.1 k.succ (sFirst μ_s) ≤
          d (q.1 k.castSucc s) pMin (q.2.2 k s) (q.2.1 k.castSucc s) pMax } =
        { q ∈ K0 | ∀ (k : Fin N) (s : Fin μ_s),
          q.1 k.succ (sFirst μ_s) ≤
            d (q.1 k.castSucc s) pMin (q.2.2 k s) (q.2.1 k.castSucc s) pMax } := rfl
    have hreassoc : K0 ∩
        ({ q | ∀ s, q.1 0 s = x₀ } ∩
        ({ q | ∀ s, q.2.1 0 s = x₀ } ∩
        ({ q | ∀ (k : Fin N) (s : Fin μ_s),
            d (q.2.1 k.castSucc s) pMax (q.2.2 k s) (q.1 k.castSucc s) pMin ≤
              q.2.1 k.succ (sLast μ_s) } ∩
        ({ q | ∀ (k : Fin N) (s : Fin μ_s),
            q.1 k.succ (sFirst μ_s) ≤
              d (q.1 k.castSucc s) pMin (q.2.2 k s) (q.2.1 k.castSucc s) pMax } ∩
        ({ q | ∀ s, q.2.2 0 (sFirst μ_s) = q.2.2 0 s } ∩
        { q | ∀ k : Fin N, h (fun s ↦ (q.1 k.castSucc s, q.2.1 k.castSucc s)) ≤ 0 }))))) =
        ((K0 ∩ { q | ∀ (k : Fin N) (s : Fin μ_s),
            d (q.2.1 k.castSucc s) pMax (q.2.2 k s) (q.1 k.castSucc s) pMin ≤
              q.2.1 k.succ (sLast μ_s) }) ∩
         (K0 ∩ { q | ∀ (k : Fin N) (s : Fin μ_s),
            q.1 k.succ (sFirst μ_s) ≤
              d (q.1 k.castSucc s) pMin (q.2.2 k s) (q.2.1 k.castSucc s) pMax })) ∩
        ({ q | ∀ s, q.1 0 s = x₀ } ∩
         ({ q | ∀ s, q.2.1 0 s = x₀ } ∩
          ({ q | ∀ s, q.2.2 0 (sFirst μ_s) = q.2.2 0 s } ∩
           { q | ∀ k : Fin N, h (fun s ↦ (q.1 k.castSucc s, q.2.1 k.castSucc s)) ≤ 0 }))) := by
      ext q; simp only [Set.mem_inter_iff]; tauto
    rw [hreassoc, hK0_ub, hK0_lb]
    exact (hcomp_ub.inter_right hcomp_lb.isClosed).inter_right
      (hcl_x0m.inter (hcl_x0p.inter (hcl_u0.inter hcl_part)))
  obtain ⟨xm₀, xp₀, u₀, hf₀⟩ := hfeas
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    hF_compact.exists_isMinOn ⟨(xm₀, xp₀, u₀), hf₀⟩ hJ.continuousOn
  refine ⟨qStar.1, qStar.2.1, qStar.2.2, ?_⟩
  rw [isMixedMonotoneMPCOptimal_iff]
  refine ⟨hqStar_mem, fun xm' xp' u' hf' ↦ ?_⟩
  exact hqStar_min (show (xm', xp', u') ∈ F from hf')

/-- Open-loop (`μ_s = 1`) global minimizer attainment corollary: no extra terminal subbox
corner assumption is required when there is a single subregion. -/
theorem exists_optimal_mixedMonotoneMPCSol_of_isCompact_fin1
    {n_x n_u n_p n_h N : ℕ} [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {J : (Fin (N + 1) → Fin 1 → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin 1 → (Fin n_x → ℝ)) →
      (Fin N → Fin 1 → (Fin n_u → ℝ)) → ℝ}
    {x₀ : Fin n_x → ℝ}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h) (hp : pMin ≤ pMax)
    (h𝕌 : IsCompact 𝕌) (hh_cont : Continuous h)
    (hJ : Continuous (fun q : (Fin (N + 1) → Fin 1 → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin 1 → (Fin n_x → ℝ)) ×
      (Fin N → Fin 1 → (Fin n_u → ℝ)) ↦ J q.1 q.2.1 q.2.2))
    (hfeas : ∃ (xMinus xPlus : Fin (N + 1) → Fin 1 → (Fin n_x → ℝ))
      (u : Fin N → Fin 1 → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u) :
    ∃ (xMinus xPlus : Fin (N + 1) → Fin 1 → (Fin n_x → ℝ))
      (u : Fin N → Fin 1 → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h J x₀ xMinus xPlus u := by
  refine exists_optimal_mixedMonotoneMPCSol_of_isCompact hd hh hp h𝕌 hh_cont hJ ?_ hfeas
  intro xMinus xPlus u hf s
  rw [isMixedMonotoneMPCFeasible_iff, isMixedMonotoneMPCFeasibleOn_iff] at hf
  rcases hf with ⟨_, _, hub, hlb, hstate, hu, _, _, hpart⟩
  let kLast : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hkLast_succ : kLast.succ = Fin.last N := by
    ext; simp only [kLast, Fin.val_succ, Fin.val_last]; have := NeZero.pos N; omega
  have hle : xMinus (Fin.last N) (sFirst 1) ≤ xPlus (Fin.last N) (sLast 1) :=
    step_reach_le hd hp hh (hkLast_succ ▸ hub kLast) (hkLast_succ ▸ hlb kLast)
      (hstate kLast) (hu kLast) (hpart kLast)
  have hs0 : s = sFirst 1 := Subsingleton.elim s (sFirst 1)
  have hs1 : s = sLast 1 := Subsingleton.elim s (sLast 1)
  rw [hs0]
  refine ⟨Set.left_mem_Icc.mpr hle, ?_⟩
  rw [← hs0, hs1]
  exact Set.right_mem_Icc.mpr hle

/-- Multi-region (`μ_s ≥ 1`) global minimizer attainment corollary when the partition constraint
`h (fun s ↦ (xMinus (Fin.last N) s, xPlus (Fin.last N) s)) ≤ 0` is enforced at terminal step `N`.
-/
theorem exists_optimal_mixedMonotoneMPCSol_of_isCompact_terminalPart
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ}
    {x₀ : Fin n_x → ℝ}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h) (hp : pMin ≤ pMax)
    (h𝕌 : IsCompact 𝕌) (hh_cont : Continuous h)
    (hJ : Continuous (fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ J q.1 q.2.1 q.2.2))
    (hterm_part : ∀ xMinus xPlus u,
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u →
        h (fun s ↦ (xMinus (Fin.last N) s, xPlus (Fin.last N) s)) ≤ 0)
    (hfeas : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u) :
    ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h J x₀ xMinus xPlus u := by
  refine exists_optimal_mixedMonotoneMPCSol_of_isCompact hd hh hp h𝕌 hh_cont hJ ?_ hfeas
  intro xMinus xPlus u hf s
  have hpN := hterm_part xMinus xPlus u hf
  have hle := hh.sub_le hpN s
  have hsub := hh.subbox_subset_outer hpN s
  exact ⟨hsub (Set.left_mem_Icc.mpr hle), hsub (Set.right_mem_Icc.mpr hle)⟩

end GlobalOptimality

/-! ### 2. Closed-Loop Invariance of the Optimal Control Law -/

section OptimalControlLawInvariance

/-- Closed-loop state/input constraint satisfaction and recursive feasibility under the canonical
optimal MPC control law `closedLoopOptimalMPCLaw`. -/
theorem closedLoopOptimalMPCLaw_invariant {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ)
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x₀ xMinus xPlus u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
        p x₀ k ∈ Set.Icc xMin xMax ∧
      closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J
        (closedLoopState f
          (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
          p x₀ k) ∈ 𝕌 ∧
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h
          (closedLoopState f
            (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
            p x₀ k) xMinus xPlus u :=
  mixedMonotoneMPC_closedLoop_invariant hd hh hRCIS
    (fun _ hf ↦ closedLoopOptimalMPCLaw_feasible_spec hf) hx₀ hp k

/-- Under Weierstrass compactness and continuity hypotheses, `closedLoopOptimalMPCLaw` selects an
actual global minimizer (`IsMixedMonotoneMPCOptimal`) at every closed-loop step `k ≥ 0` while
enforcing all state and input constraints. -/
theorem exists_closedLoopOptimalMPCLaw_invariant_of_isCompact
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    {J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    (h𝕌 : IsCompact 𝕌) (hh_cont : Continuous h)
    (hJ : Continuous (fun q : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) ×
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) ↦ J q.1 q.2.1 q.2.2))
    (hterm_corners : ∀ x xMinus xPlus u,
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x xMinus xPlus u →
        ∀ s : Fin μ_s,
          xMinus (Fin.last N) s ∈
            Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)) ∧
          xPlus (Fin.last N) s ∈
            Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)))
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x₀ xMinus xPlus u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
        p x₀ k ∈ Set.Icc xMin xMax ∧
      closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J
        (closedLoopState f
          (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
          p x₀ k) ∈ 𝕌 ∧
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J
          (closedLoopState f
            (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
            p x₀ k) xMinus xPlus u ∧
        closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J
          (closedLoopState f
            (closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J)
            p x₀ k) = u 0 (sFirst μ_s) := by
  have hinv := closedLoopOptimalMPCLaw_invariant J hd hh hRCIS hx₀ hp k
  have hp_le : pMin ≤ pMax := (hp 0).1.trans (hp 0).2
  have hopt := exists_optimal_mixedMonotoneMPCSol_of_isCompact hd hh hp_le h𝕌 hh_cont hJ
    (hterm_corners _) hinv.2.2
  exact ⟨hinv.1, hinv.2.1, closedLoopOptimalMPCLaw_spec hopt⟩

end OptimalControlLawInvariance

/-! ### 3. Relaxed-Terminal Partitioned Mixed-Monotone MPC (`\label{eq:RCIS_relax}`, eq. (6)) -/

section RelaxedTerminalMPC

private lemma implicitTerminalSet_of_relaxedTerminal
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h) (hp : pMin ≤ pMax)
    {x : Fin n_x → ℝ} {xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)}
    {u : Fin N → Fin μ_s → (Fin n_u → ℝ)}
    (hfeas : IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h x xMinus xPlus u) :
    let kIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
    let kLast : Fin (N + 1) := Fin.castSucc kIdx
    IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax
      (xMinus kLast (sFirst μ_s)) (xPlus kLast (sLast μ_s)) h
      (xMinus kLast) (xPlus kLast) (u kIdx) ∧
    IsMixedMonotoneMPCFeasibleOn d (Set.Icc xMin xMax) 𝕌 pMin pMax
      (xMinus kLast (sFirst μ_s)) (xPlus kLast (sLast μ_s)) h x xMinus xPlus u := by
  intro kIdx kLast
  rw [isRelaxedTerminalMixedMonotoneMPCFeasible_iff] at hfeas
  rcases hfeas with ⟨hx0m, hx0p, hub, hlb, hstate, hu, hterm, hu0, hpart⟩
  have hkIdx_succ : kIdx.succ = Fin.last N := by
    ext; simp only [kIdx, Fin.val_succ, Fin.val_last]; have := NeZero.pos N; omega
  have hpN_first : xMinus (Fin.last N) (sFirst μ_s) ≤ xPlus (Fin.last N) (sFirst μ_s) :=
    hh.sub_le (hpart (Fin.last N)) (sFirst μ_s)
  have hpN_last : xMinus (Fin.last N) (sLast μ_s) ≤ xPlus (Fin.last N) (sLast μ_s) :=
    hh.sub_le (hpart (Fin.last N)) (sLast μ_s)
  have hmin_le : xMinus kLast (sFirst μ_s) ≤ xMinus (Fin.last N) (sFirst μ_s) :=
    (hterm (sFirst μ_s) (Set.left_mem_Icc.mpr hpN_first)).1
  have hmax_le : xPlus (Fin.last N) (sLast μ_s) ≤ xPlus kLast (sLast μ_s) :=
    (hterm (sLast μ_s) (Set.right_mem_Icc.mpr hpN_last)).2
  have hreach_le : xMinus (Fin.last N) (sFirst μ_s) ≤ xPlus (Fin.last N) (sLast μ_s) :=
    step_reach_le hd hp hh (hkIdx_succ ▸ hub kIdx) (hkIdx_succ ▸ hlb kIdx)
      (hstate kIdx) (hu kIdx) (hpart kLast)
  refine ⟨?_, ?_⟩
  · rw [isMixedMonotoneTerminalSet_iff, isMixedMonotoneTerminalSetOn_iff]
    refine ⟨rfl, rfl, hstate kIdx, hpart kLast, hu kIdx, fun s ↦ ?_, fun s ↦ ?_⟩
    · have hle_s := hh.sub_le (hpart kLast) s
      have hsub_s := (hh.subbox_subset_outer (hpart kLast) s).trans (hstate kIdx)
      have hx_lo := hsub_s (Set.left_mem_Icc.mpr hle_s)
      have hx_hi := hsub_s (Set.right_mem_Icc.mpr hle_s)
      have hpL := Set.left_mem_Icc.mpr hp
      have hpU := Set.right_mem_Icc.mpr hp
      have hd_mono : d (xMinus kLast s) pMin (u kIdx s) (xPlus kLast s) pMax ≤
          d (xPlus kLast s) pMax (u kIdx s) (xMinus kLast s) pMin :=
        (hd.mono_left hx_lo hx_hi hx_hi hle_s hpL hpU hpU hp (hu kIdx s)).trans
          (hd.anti_right hx_hi hx_lo hx_hi hle_s hpU hpL hpU hp (hu kIdx s))
      have h_ub : d (xPlus kLast s) pMax (u kIdx s) (xMinus kLast s) pMin ≤
          xPlus (Fin.last N) (sLast μ_s) := hkIdx_succ ▸ hub kIdx s
      have h_lb : xMinus (Fin.last N) (sFirst μ_s) ≤
          d (xMinus kLast s) pMin (u kIdx s) (xPlus kLast s) pMax := hkIdx_succ ▸ hlb kIdx s
      exact ⟨hmin_le.trans h_lb, (hd_mono.trans h_ub).trans hmax_le⟩
    · have hle_s := hh.sub_le (hpart kLast) s
      have hsub_s := (hh.subbox_subset_outer (hpart kLast) s).trans (hstate kIdx)
      have hx_lo := hsub_s (Set.left_mem_Icc.mpr hle_s)
      have hx_hi := hsub_s (Set.right_mem_Icc.mpr hle_s)
      have hpL := Set.left_mem_Icc.mpr hp
      have hpU := Set.right_mem_Icc.mpr hp
      have hd_mono : d (xMinus kLast s) pMin (u kIdx s) (xPlus kLast s) pMax ≤
          d (xPlus kLast s) pMax (u kIdx s) (xMinus kLast s) pMin :=
        (hd.mono_left hx_lo hx_hi hx_hi hle_s hpL hpU hpU hp (hu kIdx s)).trans
          (hd.anti_right hx_hi hx_lo hx_hi hle_s hpU hpL hpU hp (hu kIdx s))
      have h_ub : d (xPlus kLast s) pMax (u kIdx s) (xMinus kLast s) pMin ≤
          xPlus (Fin.last N) (sLast μ_s) := hkIdx_succ ▸ hub kIdx s
      have h_lb : xMinus (Fin.last N) (sFirst μ_s) ≤
          d (xMinus kLast s) pMin (u kIdx s) (xPlus kLast s) pMax := hkIdx_succ ▸ hlb kIdx s
      exact ⟨(hmin_le.trans h_lb).trans hd_mono, h_ub.trans hmax_le⟩
  · rw [isMixedMonotoneMPCFeasibleOn_iff]
    refine ⟨hx0m, hx0p, hub, hlb, hstate, hu, fun _ hy ↦ ?_, hu0, fun k ↦ hpart k.castSucc⟩
    exact ⟨hmin_le.trans hy.1, hy.2.trans hmax_le⟩

/-- One-step recursive feasibility and constraint satisfaction for relaxed-terminal partitioned
mixed-monotone MPC (`\label{eq:RCIS_relax}`, eq. (6)) without an explicit terminal set `𝕏_f`. -/
theorem relaxedTerminalMixedMonotoneMPC_step_feasible
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    {x : Fin n_x → ℝ} {xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)}
    {u : Fin N → Fin μ_s → (Fin n_u → ℝ)}
    (hfeas : IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h x xMinus xPlus u) :
    x ∈ Set.Icc xMin xMax ∧ u 0 (sFirst μ_s) ∈ 𝕌 ∧
      ∀ p ∈ Set.Icc pMin pMax, f x (u 0 (sFirst μ_s)) p ∈ Set.Icc xMin xMax ∧
        ∃ (xMinus' xPlus' : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
          (u' : Fin N → Fin μ_s → (Fin n_u → ℝ)),
          IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
            h (f x (u 0 (sFirst μ_s)) p) xMinus' xPlus' u' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rcases k with _ | m
  · have hfeas' := hfeas
    rw [isRelaxedTerminalMixedMonotoneMPCFeasible_iff] at hfeas'
    rcases hfeas' with ⟨hx0m, hx0p, hub, hlb, hstate, hu, hterm, _, hpart⟩
    obtain ⟨hx_mem, hu0, hreach⟩ := init_and_oneStep_reach hd hx0m hx0p
      (hub 0 (sFirst μ_s)) (hlb 0 (sFirst μ_s)) (hstate 0) (hu 0 (sFirst μ_s))
    refine ⟨hx_mem, hu0, fun p hp ↦ ?_⟩
    set xNext := f x (u 0 (sFirst μ_s)) p
    have hreach_p := hreach p hp
    have hxNext_eq : xNext = x := by
      have h0 : (0 : Fin 1).succ = Fin.last 1 := by ext; simp
      have h_in_x0 : xNext ∈
          Set.Icc (xMinus (Fin.last 1) (sFirst μ_s)) (xPlus (Fin.last 1) (sLast μ_s)) :=
        h0 ▸ hreach_p
      have h0c : (⟨Nat.succ 0 - 1, Nat.sub_lt (NeZero.pos (Nat.succ 0)) Nat.one_pos⟩ :
          Fin (Nat.succ 0)).castSucc = 0 := rfl
      have h_eq_m : xMinus (Fin.last 1) (sFirst μ_s) = x := by
        have hsub := hterm (sFirst μ_s)
          (Set.left_mem_Icc.mpr (hh.sub_le (hpart (Fin.last 1)) (sFirst μ_s)))
        rw [h0c, hx0m (sFirst μ_s), hx0p (sLast μ_s), Set.Icc_self,
          Set.mem_singleton_iff] at hsub
        exact hsub
      have h_eq_p : xPlus (Fin.last 1) (sLast μ_s) = x := by
        have hsub := hterm (sLast μ_s)
          (Set.right_mem_Icc.mpr (hh.sub_le (hpart (Fin.last 1)) (sLast μ_s)))
        rw [h0c, hx0m (sFirst μ_s), hx0p (sLast μ_s), Set.Icc_self,
          Set.mem_singleton_iff] at hsub
        exact hsub
      rw [h_eq_m, h_eq_p, Set.Icc_self, Set.mem_singleton_iff] at h_in_x0
      exact h_in_x0
    refine ⟨hxNext_eq ▸ hx_mem, xMinus, xPlus, u, ?_⟩
    rw [hxNext_eq]
    exact hfeas
  · have hfeas_copy := hfeas
    rw [isRelaxedTerminalMixedMonotoneMPCFeasible_iff] at hfeas_copy
    rcases hfeas_copy with ⟨hx0m, hx0p, hub, hlb, hstate, hu, _, _, hpart_all⟩
    obtain ⟨hx_mem, hu0, hreach⟩ := init_and_oneStep_reach hd hx0m hx0p
      (hub 0 (sFirst μ_s)) (hlb 0 (sFirst μ_s)) (hstate 0) (hu 0 (sFirst μ_s))
    refine ⟨hx_mem, hu0, fun p hp ↦ ?_⟩
    set xNext := f x (u 0 (sFirst μ_s)) p
    have hp_le : pMin ≤ pMax := hp.1.trans hp.2
    obtain ⟨hRCIS, hfeasOn⟩ := implicitTerminalSet_of_relaxedTerminal hd hh hp_le hfeas
    rw [isMixedMonotoneTerminalSet_iff] at hRCIS
    let kIdx : Fin (m + 2) := ⟨(m + 2) - 1, Nat.sub_lt (NeZero.pos (m + 2)) Nat.one_pos⟩
    let kLast : Fin (m + 3) := Fin.castSucc kIdx
    have hRCIS' : IsMixedMonotoneTerminalSetOn d (Set.Icc xMin xMax) 𝕌 pMin pMax
        (xMinus kLast (sFirst μ_s)) (xPlus kLast (sLast μ_s)) h
        (xMinus kLast) (xPlus kLast) (u kIdx) := hRCIS
    have hfeasOn' : IsMixedMonotoneMPCFeasibleOn (N := m + 2) d (Set.Icc xMin xMax) 𝕌 pMin pMax
        (xMinus kLast (sFirst μ_s)) (xPlus kLast (sLast μ_s)) h x xMinus xPlus u := hfeasOn
    have hstep2 := (step_feasible_on_add_two hd hh hRCIS' hfeasOn').2.2 p hp
    rcases hstep2 with ⟨hxNext_box, sStar, hsStar, hterm_min, hterm_max, _, _, _, _, _, _⟩
    rw [isMixedMonotoneTerminalSetOn_iff] at hRCIS'
    rcases hRCIS' with ⟨_, _, hsub_rcis, hpart_rcis, hu_rcis, hlb_rcis, hub_rcis⟩
    let termMinus : Fin μ_s → (Fin n_x → ℝ) := xMinus kLast
    let termPlus : Fin μ_s → (Fin n_x → ℝ) := xPlus kLast
    let termCtrl : Fin μ_s → (Fin n_u → ℝ) := u kIdx
    let xMinusNext : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ) := fun k ↦
      if k.val = 0 then fun _ ↦ xNext
      else if hk : k.val < m + 1 then xMinus ⟨k.val + 1, by omega⟩ else termMinus
    let xPlusNext : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ) := fun k ↦
      if k.val = 0 then fun _ ↦ xNext
      else if hk : k.val < m + 1 then xPlus ⟨k.val + 1, by omega⟩ else termPlus
    let uNext : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ) := fun k ↦
      if k.val = 0 then fun _ ↦ u 1 sStar
      else if hk : k.val < m + 1 then u ⟨k.val + 1, by omega⟩ else termCtrl
    have hsub1 := (hh.subbox_subset_outer (hpart_all 1) sStar).trans (hstate 1)
    have hxLo1 := hsub1 (Set.left_mem_Icc.mpr (hsStar.1.trans hsStar.2))
    have hxHi1 := hsub1 (Set.right_mem_Icc.mpr (hsStar.1.trans hsStar.2))
    have hxM1 := hsub1 hsStar
    have hpL := Set.left_mem_Icc.mpr hp_le
    have hpU := Set.right_mem_Icc.mpr hp_le
    have hbnds_lb : d (xMinus 1 sStar) pMin (u 1 sStar) (xPlus 1 sStar) pMax ≤
        d xNext pMin (u 1 sStar) xNext pMax :=
      (hd.mono_left hxLo1 hxM1 hxHi1 hsStar.1 hpL hpL hpU le_rfl (hu 1 sStar)).trans
        (hd.anti_right hxM1 hxM1 hxHi1 hsStar.2 hpL hpU hpU le_rfl (hu 1 sStar))
    have hbnds_ub : d xNext pMax (u 1 sStar) xNext pMin ≤
        d (xPlus 1 sStar) pMax (u 1 sStar) (xMinus 1 sStar) pMin :=
      (hd.mono_left hxM1 hxHi1 hxM1 hsStar.2 hpU hpU hpL le_rfl (hu 1 sStar)).trans
        (hd.anti_right hxHi1 hxLo1 hxM1 hsStar.1 hpU hpL hpL le_rfl (hu 1 sStar))
    have hlast_m : xMinusNext (Fin.last (m + 2)) = termMinus := by simp [xMinusNext]
    have hlast_p : xPlusNext (Fin.last (m + 2)) = termPlus := by simp [xPlusNext]
    have hprev_m : xMinusNext (Fin.castSucc kIdx) = termMinus := by simp [xMinusNext, kIdx]
    have hprev_p : xPlusNext (Fin.castSucc kIdx) = termPlus := by simp [xPlusNext, kIdx]
    refine ⟨hxNext_box, xMinusNext, xPlusNext, uNext, ?_⟩
    rw [isRelaxedTerminalMixedMonotoneMPCFeasible_iff]
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun k s ↦ ?_, fun k s ↦ ?_, fun k ↦ ?_,
      fun k s ↦ ?_, fun s ↦ ?_, fun _ ↦ rfl, fun k ↦ ?_⟩
    · have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · obtain rfl : k = 0 := Fin.ext hk0
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hxp1 : xPlusNext (0 : Fin 2).succ = termPlus := by
            dsimp only [xPlusNext]; simp
          have h1s : (1 : Fin 2).succ = Fin.last 2 := by ext; simp
          have hxm0 : xMinusNext (0 : Fin 2).castSucc = fun _ ↦ xNext := by simp [xMinusNext]
          have hxp0 : xPlusNext (0 : Fin 2).castSucc = fun _ ↦ xNext := by simp [xPlusNext]
          have hu0' : uNext 0 = fun _ ↦ u 1 sStar := by simp [uNext]
          rw [hxm0, hxp0, hu0', hxp1]
          exact (hbnds_ub.trans (h1s ▸ hub 1 sStar)).trans hterm_max
        · have hxm0 : xMinusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
            simp [xMinusNext]
          have hxp0 : xPlusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
            simp [xPlusNext]
          have hxp1 : xPlusNext (0 : Fin (m + 2)).succ = xPlus ⟨2, by omega⟩ := by
            dsimp only [xPlusNext]; simp [hm]
          have h2_eq : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
          have hu0' : uNext 0 = fun _ ↦ u 1 sStar := by simp [uNext]
          rw [hxm0, hxp0, hu0', hxp1, ← h2_eq]
          exact hbnds_ub.trans (hub 1 sStar)
      · by_cases hkm : k.val ≤ m
        · let k' : Fin (m + 2) := ⟨k.val + 1, by omega⟩
          have hxmc : xMinusNext k.castSucc = xMinus k'.castSucc := by
            dsimp only [xMinusNext]; simp [hk0, show k.val < m + 1 by omega, k']
          have hxpc : xPlusNext k.castSucc = xPlus k'.castSucc := by
            dsimp only [xPlusNext]; simp [hk0, show k.val < m + 1 by omega, k']
          have huk : uNext k = u k' := by
            dsimp only [uNext]; simp [hk0, show k.val < m + 1 by omega, k']
          rw [hxmc, hxpc, huk]
          by_cases hlt : k.val < m
          · have hxps : xPlusNext k.succ = xPlus k'.succ := by
              dsimp only [xPlusNext]; simp [show k.val + 1 < m + 1 by omega, k']
            rw [hxps]; exact hub k' s
          · have hkeq : k.val = m := by omega
            have hk'_eq : k' = Fin.last (m + 1) := by ext; simp [k', hkeq]
            have hxps : xPlusNext k.succ = termPlus := by
              dsimp only [xPlusNext]; simp [hkeq]
            rw [hxps, hk'_eq]; exact (hub (Fin.last (m + 1)) s).trans hterm_max
        · have hkeq : k.val = m + 1 := by omega
          have hxmc : xMinusNext k.castSucc = termMinus := by
            dsimp only [xMinusNext]; simp [hkeq]
          have hxpc : xPlusNext k.castSucc = termPlus := by
            dsimp only [xPlusNext]; simp [hkeq]
          have huk : uNext k = termCtrl := by
            dsimp only [uNext]; simp [hkeq]
          have hxps : xPlusNext k.succ = termPlus := by
            dsimp only [xPlusNext]; simp [hkeq]
          rw [hxmc, hxpc, huk, hxps]; exact (hub_rcis s).2
    · have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · obtain rfl : k = 0 := Fin.ext hk0
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hxm1 : xMinusNext (0 : Fin 2).succ = termMinus := by
            dsimp only [xMinusNext]; simp
          have h1s : (1 : Fin 2).succ = Fin.last 2 := by ext; simp
          have hxm0 : xMinusNext (0 : Fin 2).castSucc = fun _ ↦ xNext := by simp [xMinusNext]
          have hxp0 : xPlusNext (0 : Fin 2).castSucc = fun _ ↦ xNext := by simp [xPlusNext]
          have hu0' : uNext 0 = fun _ ↦ u 1 sStar := by simp [uNext]
          rw [hxm0, hxp0, hu0', hxm1]
          exact hterm_min.trans ((h1s ▸ hlb 1 sStar).trans hbnds_lb)
        · have hxm0 : xMinusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
            simp [xMinusNext]
          have hxp0 : xPlusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
            simp [xPlusNext]
          have hxm1 : xMinusNext (0 : Fin (m + 2)).succ = xMinus ⟨2, by omega⟩ := by
            dsimp only [xMinusNext]; simp [hm]
          have h2_eq : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
          have hu0' : uNext 0 = fun _ ↦ u 1 sStar := by simp [uNext]
          rw [hxm0, hxp0, hu0', hxm1, ← h2_eq]
          exact (hlb 1 sStar).trans hbnds_lb
      · by_cases hkm : k.val ≤ m
        · let k' : Fin (m + 2) := ⟨k.val + 1, by omega⟩
          have hxmc : xMinusNext k.castSucc = xMinus k'.castSucc := by
            dsimp only [xMinusNext]; simp [hk0, show k.val < m + 1 by omega, k']
          have hxpc : xPlusNext k.castSucc = xPlus k'.castSucc := by
            dsimp only [xPlusNext]; simp [hk0, show k.val < m + 1 by omega, k']
          have huk : uNext k = u k' := by
            dsimp only [uNext]; simp [hk0, show k.val < m + 1 by omega, k']
          rw [hxmc, hxpc, huk]
          by_cases hlt : k.val < m
          · have hxms : xMinusNext k.succ = xMinus k'.succ := by
              dsimp only [xMinusNext]; simp [show k.val + 1 < m + 1 by omega, k']
            rw [hxms]; exact hlb k' s
          · have hkeq : k.val = m := by omega
            have hk'_eq : k' = Fin.last (m + 1) := by ext; simp [k', hkeq]
            have hxms : xMinusNext k.succ = termMinus := by
              dsimp only [xMinusNext]; simp [hkeq]
            rw [hxms, hk'_eq]; exact hterm_min.trans (hlb (Fin.last (m + 1)) s)
        · have hkeq : k.val = m + 1 := by omega
          have hxmc : xMinusNext k.castSucc = termMinus := by
            dsimp only [xMinusNext]; simp [hkeq]
          have hxpc : xPlusNext k.castSucc = termPlus := by
            dsimp only [xPlusNext]; simp [hkeq]
          have huk : uNext k = termCtrl := by
            dsimp only [uNext]; simp [hkeq]
          have hxms : xMinusNext k.succ = termMinus := by
            dsimp only [xMinusNext]; simp [hkeq]
          rw [hxmc, hxpc, huk, hxms]; exact (hlb_rcis s).1
    · have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · obtain rfl : k = 0 := Fin.ext hk0
        have hxm0 : xMinusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
          simp [xMinusNext]
        have hxp0 : xPlusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
          simp [xPlusNext]
        rw [hxm0, hxp0]
        simpa only [Set.Icc_self, Set.singleton_subset_iff] using hxNext_box
      · by_cases hkm : k.val ≤ m
        · let k' : Fin (m + 2) := ⟨k.val + 1, by omega⟩
          have hxmc : xMinusNext k.castSucc = xMinus k'.castSucc := by
            dsimp only [xMinusNext]; simp [hk0, show k.val < m + 1 by omega, k']
          have hxpc : xPlusNext k.castSucc = xPlus k'.castSucc := by
            dsimp only [xPlusNext]; simp [hk0, show k.val < m + 1 by omega, k']
          rw [hxmc, hxpc]; exact hstate k'
        · have hkeq : k.val = m + 1 := by omega
          have hxmc : xMinusNext k.castSucc = termMinus := by
            dsimp only [xMinusNext]; simp [hkeq]
          have hxpc : xPlusNext k.castSucc = termPlus := by
            dsimp only [xPlusNext]; simp [hkeq]
          rw [hxmc, hxpc]; exact hsub_rcis
    · have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · obtain rfl : k = 0 := Fin.ext hk0
        have hu0' : uNext 0 = fun _ ↦ u 1 sStar := by simp [uNext]
        rw [hu0']; exact hu 1 sStar
      · by_cases hkm : k.val ≤ m
        · let k' : Fin (m + 2) := ⟨k.val + 1, by omega⟩
          have huk : uNext k = u k' := by
            dsimp only [uNext]; simp [hk0, show k.val < m + 1 by omega, k']
          rw [huk]; exact hu k' s
        · have hkeq : k.val = m + 1 := by omega
          have huk : uNext k = termCtrl := by
            dsimp only [uNext]; simp [hkeq]
          rw [huk]; exact hu_rcis s
    · rw [hlast_m, hlast_p, hprev_m, hprev_p]
      exact hh.subbox_subset_outer hpart_rcis s
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [hlast_m, hlast_p]; exact hpart_rcis
      · have hjlt := j.isLt
        by_cases hj0 : j.val = 0
        · obtain rfl : j = 0 := Fin.ext hj0
          have hxm0 : xMinusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
            simp [xMinusNext]
          have hxp0 : xPlusNext (0 : Fin (m + 2)).castSucc = fun _ ↦ xNext := by
            simp [xPlusNext]
          rw [hxm0, hxp0]; exact hh.const_feasible xNext
        · by_cases hjm : j.val ≤ m
          · let j' : Fin (m + 2) := ⟨j.val + 1, by omega⟩
            have hxmc : xMinusNext j.castSucc = xMinus j'.castSucc := by
              dsimp only [xMinusNext]; simp [hj0, show j.val < m + 1 by omega, j']
            have hxpc : xPlusNext j.castSucc = xPlus j'.castSucc := by
              dsimp only [xPlusNext]; simp [hj0, show j.val < m + 1 by omega, j']
            rw [hxmc, hxpc]; exact hpart_all j'.castSucc
          · have hjeq : j.val = m + 1 := by omega
            have hxmc : xMinusNext j.castSucc = termMinus := by
              dsimp only [xMinusNext]; simp [hjeq]
            have hxpc : xPlusNext j.castSucc = termPlus := by
              dsimp only [xPlusNext]; simp [hjeq]
            rw [hxmc, hxpc]; exact hpart_rcis

/-- Closed-loop state/input constraint satisfaction and recursive feasibility for relaxed-terminal
partitioned mixed-monotone MPC (`\label{eq:RCIS_relax}`, eq. (6)). -/
theorem relaxedTerminalMixedMonotoneMPC_closedLoop_invariant
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    {π : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hπ : ∀ x, (∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h x xMinus xPlus u) →
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h x xMinus xPlus u ∧
          π x = u 0 (sFirst μ_s))
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h x₀ xMinus xPlus u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f π p x₀ k ∈ Set.Icc xMin xMax ∧
      π (closedLoopState f π p x₀ k) ∈ 𝕌 ∧
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
          h (closedLoopState f π p x₀ k) xMinus xPlus u :=
  closedLoop_invariant_of_step
    (IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h)
    (fun _ _ _ _ hf ↦ relaxedTerminalMixedMonotoneMPC_step_feasible hd hh hf) hπ hx₀ hp k

/-- Concrete non-vacuity witness showing `IsRelaxedTerminalMixedMonotoneMPCFeasible` holds for the
open-loop unstable scalar system `f x u p = 2 • x + u + p` with `p ∈ [-1/4, 1/4]`, `u ∈ [-2, 2]`,
`x ∈ [-2, 2]`, `x₀ = 1`, horizon `N = 2`, and 4-leaf `BoxSplitTree` partitioning without any
explicit terminal set `𝕏_f`. -/
theorem exists_fin1_relaxedTerminalMPC_feasible_witness :
    ∃ (t : BoxSplitTree 1)
      (xMinus xPlus : Fin 3 → Fin t.leafCount → (Fin 1 → ℝ))
      (u : Fin 2 → Fin t.leafCount → (Fin 1 → ℝ)),
      t.leafCount = 4 ∧
      IsBoxPartitionConstraint t.constraintFun ∧
      IsRelaxedTerminalMixedMonotoneMPCFeasible (N := 2)
        (fun x p u _ _ ↦ (2 : ℝ) • x + u + p)
        (fun _ ↦ -2) (fun _ ↦ 2) (Set.Icc (fun _ ↦ -2) (fun _ ↦ 2))
        (fun _ ↦ -1 / 4) (fun _ ↦ 1 / 4)
        t.constraintFun (fun _ ↦ 1) xMinus xPlus u := by
  let tL : BoxSplitTree 1 := .node 0 .leaf .leaf
  let t : BoxSplitTree 1 := .node 0 tL tL
  let boxes : Fin t.leafCount → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    t.evalBoxes (fun _ ↦ -1) (fun _ ↦ 1)
  let x1Minus : Fin t.leafCount → (Fin 1 → ℝ) := fun s ↦ (boxes s).1
  let x1Plus : Fin t.leafCount → (Fin 1 → ℝ) := fun s ↦ (boxes s).2
  let u1 : Fin t.leafCount → (Fin 1 → ℝ) :=
    ![fun _ ↦ 3 / 2, fun _ ↦ 1 / 2, fun _ ↦ -1 / 2, fun _ ↦ -3 / 2]
  have hboxes_eq : (fun s ↦ (x1Minus s, x1Plus s)) = boxes := by ext s <;> rfl
  have hpart1 : t.constraintFun (fun s ↦ (x1Minus s, x1Plus s)) ≤ 0 := by
    rw [hboxes_eq]
    exact t.constraintFun_evalBoxes_nonpos (fun _ ↦ by norm_num)
  have h0_eq : x1Minus (sFirst t.leafCount) = fun _ ↦ -1 := t.evalBoxes_first_fst _ _
  have h3_eq : x1Plus (sLast t.leafCount) = fun _ ↦ 1 := t.evalBoxes_last_snd _ _
  let s0 : Fin t.leafCount := 0
  let s1 : Fin t.leafCount := 1
  let s2 : Fin t.leafCount := 2
  let s3 : Fin t.leafCount := 3
  have hs_cases : ∀ s : Fin t.leafCount, s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 := by
    rintro ⟨_ | _ | _ | _ | _, hs⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · simp only [t, tL, BoxSplitTree.leafCount_node, BoxSplitTree.leafCount_leaf] at hs
      omega
  have htL_eval : ∀ (xL xU : Fin 1 → ℝ),
      tL.evalBoxes xL xU 0 = (xL, Function.update xU (0 : Fin 1) ((xL 0 + xU 0) / 2)) ∧
      tL.evalBoxes xL xU 1 = (Function.update xL (0 : Fin 1) ((xL 0 + xU 0) / 2), xU) := by
    intro xL xU
    refine ⟨?_, ?_⟩
    · change (BoxSplitTree.node 0 BoxSplitTree.leaf BoxSplitTree.leaf).evalBoxes xL xU
        (Fin.castAdd BoxSplitTree.leaf.leafCount 0) = _
      rw [BoxSplitTree.evalBoxes_node, Fin.addCases_left]
      simp [BoxSplitTree.evalBoxes_leaf]
    · change (BoxSplitTree.node 0 BoxSplitTree.leaf BoxSplitTree.leaf).evalBoxes xL xU
        (Fin.natAdd BoxSplitTree.leaf.leafCount 0) = _
      rw [BoxSplitTree.evalBoxes_node, Fin.addCases_right]
      simp [BoxSplitTree.evalBoxes_leaf]
  have ht_eval : ∀ (j : Fin tL.leafCount),
      boxes (Fin.castAdd tL.leafCount j) =
        tL.evalBoxes (fun _ ↦ -1)
          (Function.update (fun _ ↦ (1 : ℝ)) (0 : Fin 1) (((-1 : ℝ) + 1) / 2)) j ∧
      boxes (Fin.natAdd tL.leafCount j) =
        tL.evalBoxes (Function.update (fun _ ↦ (-1 : ℝ)) (0 : Fin 1) (((-1 : ℝ) + 1) / 2))
          (fun _ ↦ 1) j := by
    intro j
    refine ⟨?_, ?_⟩
    · change (BoxSplitTree.node 0 tL tL).evalBoxes (fun _ ↦ -1) (fun _ ↦ 1)
        (Fin.castAdd tL.leafCount j) = _
      rw [BoxSplitTree.evalBoxes_node, Fin.addCases_left]
    · change (BoxSplitTree.node 0 tL tL).evalBoxes (fun _ ↦ -1) (fun _ ↦ 1)
        (Fin.natAdd tL.leafCount j) = _
      rw [BoxSplitTree.evalBoxes_node, Fin.addCases_right]
  have hb0 : x1Minus s0 = (fun _ ↦ -1) ∧ x1Plus s0 = (fun _ ↦ -1 / 2) := by
    have hs : s0 = Fin.castAdd tL.leafCount (0 : Fin tL.leafCount) := rfl
    rw [hs]; dsimp only [x1Minus, x1Plus]; rw [(ht_eval 0).1, (htL_eval _ _).1]
    refine ⟨rfl, ?_⟩; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  have hb1 : x1Minus s1 = (fun _ ↦ -1 / 2) ∧ x1Plus s1 = (fun _ ↦ 0) := by
    have hs : s1 = Fin.castAdd tL.leafCount (1 : Fin tL.leafCount) := rfl
    rw [hs]; dsimp only [x1Minus, x1Plus]; rw [(ht_eval 1).1, (htL_eval _ _).2]
    refine ⟨?_, ?_⟩
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  have hb2 : x1Minus s2 = (fun _ ↦ 0) ∧ x1Plus s2 = (fun _ ↦ 1 / 2) := by
    have hs : s2 = Fin.natAdd tL.leafCount (0 : Fin tL.leafCount) := rfl
    rw [hs]; dsimp only [x1Minus, x1Plus]; rw [(ht_eval 0).2, (htL_eval _ _).1]
    refine ⟨?_, ?_⟩
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  have hb3 : x1Minus s3 = (fun _ ↦ 1 / 2) ∧ x1Plus s3 = (fun _ ↦ 1) := by
    have hs : s3 = Fin.natAdd tL.leafCount (1 : Fin tL.leafCount) := rfl
    rw [hs]; dsimp only [x1Minus, x1Plus]; rw [(ht_eval 1).2, (htL_eval _ _).2]
    refine ⟨?_, rfl⟩; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  have hu0 : u1 s0 = fun _ ↦ 3 / 2 := rfl
  have hu1 : u1 s1 = fun _ ↦ 1 / 2 := rfl
  have hu2 : u1 s2 = fun _ ↦ -1 / 2 := rfl
  have hu3 : u1 s3 = fun _ ↦ -3 / 2 := rfl
  have hpart_t := isBoxPartitionConstraint_boxSplitTree t
  refine ⟨t,
    ![fun _ _ ↦ 1, x1Minus, x1Minus],
    ![fun _ _ ↦ 1, x1Plus, x1Plus],
    ![fun _ _ ↦ -2, u1],
    rfl, hpart_t, ?_⟩
  rw [isRelaxedTerminalMixedMonotoneMPCFeasible_iff]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun k s ↦ ?_, fun k s ↦ ?_, fun k ↦ ?_,
    fun k s ↦ ?_, fun s ↦ ?_, fun _ ↦ rfl, fun k ↦ ?_⟩
  · fin_cases k
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      change (2 : ℝ) * 1 + (-2 : ℝ) + (1 / 4 : ℝ) ≤ x1Plus (sLast t.leafCount) 0
      rw [h3_eq]; norm_num
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      change (2 : ℝ) * x1Plus s 0 + u1 s 0 + (1 / 4 : ℝ) ≤ x1Plus (sLast t.leafCount) 0
      rw [h3_eq]
      rcases hs_cases s with rfl | rfl | rfl | rfl
      · rw [hb0.2, hu0]; norm_num
      · rw [hb1.2, hu1]; norm_num
      · rw [hb2.2, hu2]; norm_num
      · rw [hb3.2, hu3]; norm_num
  · fin_cases k
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      change x1Minus (sFirst t.leafCount) 0 ≤ (2 : ℝ) * 1 + (-2 : ℝ) + (-1 / 4 : ℝ)
      rw [h0_eq]; norm_num
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      change x1Minus (sFirst t.leafCount) 0 ≤ (2 : ℝ) * x1Minus s 0 + u1 s 0 + (-1 / 4 : ℝ)
      rw [h0_eq]
      rcases hs_cases s with rfl | rfl | rfl | rfl
      · rw [hb0.1, hu0]; norm_num
      · rw [hb1.1, hu1]; norm_num
      · rw [hb2.1, hu2]; norm_num
      · rw [hb3.1, hu3]; norm_num
  · fin_cases k
    · exact Set.Icc_subset_Icc (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num)
        (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num)
    · change Set.Icc (x1Minus (sFirst t.leafCount)) (x1Plus (sLast t.leafCount)) ⊆ _
      rw [h0_eq, h3_eq]
      exact Set.Icc_subset_Icc (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  · fin_cases k
    · exact ⟨fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num,
        fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num⟩
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        rcases hs_cases s with rfl | rfl | rfl | rfl <;> simp [hu0, hu1, hu2, hu3] <;> norm_num
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        rcases hs_cases s with rfl | rfl | rfl | rfl <;> simp [hu0, hu1, hu2, hu3] <;> norm_num
  · change Set.Icc (x1Minus s) (x1Plus s) ⊆
      Set.Icc (x1Minus (sFirst t.leafCount)) (x1Plus (sLast t.leafCount))
    exact hpart_t.subbox_subset_outer hpart1 s
  · fin_cases k
    · exact hpart_t.const_feasible _
    · exact hpart1
    · exact hpart1

end RelaxedTerminalMPC

end Papers.arxiv_2408_17348
