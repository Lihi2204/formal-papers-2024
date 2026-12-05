module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis D. Grontas, Anastasios Tsiamis,
   John Lygeros, "Operator Splitting for Convex Constrained Markov Decision Processes",
   arXiv:2412.14002, https://arxiv.org/abs/2412.14002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14002.Algorithm
public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Feasible Convergence Analysis for OS-CMDP

Formalization of the feasible-instance convergence theory of Grontas, Tsiamis, and Lygeros,
*Operator Splitting for Convex Constrained Markov Decision Processes* (`arXiv:2412.14002`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Assumption 1 (`\label{assum:feasible_constraint_qualification}`, lines 608–613)**:
   `HasFeasibleConstraintQualification`, requiring either strict feasibility
   $\mathcal{D} \cap \mathrm{rint} \mathcal{C} \neq \emptyset$ or polyhedral feasibility
   ($\mathcal{C}$ a convex polyhedron with $\mathcal{D} \cap \mathcal{C} \neq \emptyset$).
2. **KKT / Saddle-Point Optimality (Equation (17), lines 751–757)**:
   `IsCmdpKKTPair`, `isCmdpOptimalOccupancy_of_isCmdpKKTPair`,
   `exists_isCmdpKKTPair_of_assumption1` (via Fenchel–Rockafellar qualification on the affine
   hull of $\mathcal{C}$ in Case (i) and polyhedral active-cone Farkas splitting in Case (ii)),
   and `exists_fixedPoint_exactOsCmdpStep_of_assumption1`.
3. **Convergence of Exact, Relaxed, and Summably Inexact OS-CMDP (Proposition 2, Section V, and
   Section VI)**: `prop_nominal_relaxed_convergence` ($\omega \in (0, 2)$),
   `prop_nominal_exact_convergence` ($\omega = 1$, Proposition 2 verbatim),
   `prop_inexact_qrpi_convergence` (summable inner errors $\sum_{k=0}^\infty e_k < \infty$), and
   geometric summability helpers.
4. **Non-Vacuity Witnesses**: concrete `Fin 2 × Unit` CMDP witnesses for both Case (i) and
   Case (ii) with non-degenerate $d^\star \neq 0$ and $w^\star \neq 0$.

## Main declarations

- `Papers.arxiv_2412_14002.HasFeasibleConstraintQualification`,
  `Papers.arxiv_2412_14002.HasFeasibleConstraintQualification.nonempty_inter`.
- `Papers.arxiv_2412_14002.IsCmdpKKTPair`,
  `Papers.arxiv_2412_14002.isCmdpOptimalOccupancy_of_isCmdpKKTPair`,
  `Papers.arxiv_2412_14002.exists_isCmdpKKTPair_of_assumption1`,
  `Papers.arxiv_2412_14002.exists_fixedPoint_exactOsCmdpStep_of_assumption1`.
- `Papers.arxiv_2412_14002.prop_nominal_relaxed_convergence`,
  `Papers.arxiv_2412_14002.prop_nominal_exact_convergence`,
  `Papers.arxiv_2412_14002.prop_inexact_qrpi_convergence`,
  `Papers.arxiv_2412_14002.summable_of_le_mul_pow`,
  `Papers.arxiv_2412_14002.prop_inexact_qrpi_iter_convergence_of_geometric_error`.
- `Papers.arxiv_2412_14002.caseI_witness`, `Papers.arxiv_2412_14002.caseII_witness`.

## Source correspondence

Corresponds to `oscmdp_arxiv.tex`:
- Section IV.B (`\label{assum:feasible_constraint_qualification}`, lines 608–613;
  `\label{prop:nominal_exact_convergence}`, lines 619–624) and Appendix B (lines 1194–1202).
- Section IV.D, Equation (17) (`\label{eq:optimality}`, lines 751–757).
- Section V, Inexact QRPI (lines 795–798).
- Section VI, Relaxation ($\omega \in (0, 2)$, lines 835–842).

## Formalization Notes

All definitions and theorems faithfully formalize Sections IV.B, IV.D, V, and VI of the source.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_14002

open scoped BigOperators ENNReal NNReal InnerProductSpace Topology
open Filter Set

/-! ### Assumption 1: Feasible Constraint Qualification -/

section Assumption1

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- **Assumption 1**: either strict feasibility
$\mathcal{D} \cap \mathrm{rint} \mathcal{C} \neq \emptyset$ holds, or $\mathcal{C}$ is a
convex polyhedron and $\mathcal{D} \cap \mathcal{C} \neq \emptyset$. -/
@[expose] def HasFeasibleConstraintQualification (M : ConstrainedMDP S A) : Prop :=
  (occupancySet M.toTabularMDP ∩ intrinsicInterior ℝ M.C).Nonempty ∨
    (TauCeti.IsConvexPolyhedron M.C ∧ (occupancySet M.toTabularMDP ∩ M.C).Nonempty)

/-- Definitional unfolding of `HasFeasibleConstraintQualification`. -/
lemma hasFeasibleConstraintQualification_def (M : ConstrainedMDP S A) :
    HasFeasibleConstraintQualification M ↔
      (occupancySet M.toTabularMDP ∩ intrinsicInterior ℝ M.C).Nonempty ∨
        (TauCeti.IsConvexPolyhedron M.C ∧ (occupancySet M.toTabularMDP ∩ M.C).Nonempty) :=
  Iff.rfl

/-- Simp characterization of `HasFeasibleConstraintQualification`. -/
@[simp]
lemma hasFeasibleConstraintQualification_iff (M : ConstrainedMDP S A) :
    HasFeasibleConstraintQualification M ↔
      (occupancySet M.toTabularMDP ∩ intrinsicInterior ℝ M.C).Nonempty ∨
        (TauCeti.IsConvexPolyhedron M.C ∧ (occupancySet M.toTabularMDP ∩ M.C).Nonempty) :=
  Iff.rfl

/-- Under Assumption 1, the feasible occupancy set $\mathcal{D} \cap \mathcal{C}$ is nonempty. -/
lemma HasFeasibleConstraintQualification.nonempty_inter {M : ConstrainedMDP S A}
    (h : HasFeasibleConstraintQualification M) :
    (occupancySet M.toTabularMDP ∩ M.C).Nonempty := by
  rcases h with ⟨d, hdD, hdC⟩ | ⟨_, hne⟩
  · exact ⟨d, hdD, intrinsicInterior_subset hdC⟩
  · exact hne

end Assumption1

/-! ### KKT Optimality Conditions and Existence Under Assumption 1 -/

section KKTOptimality

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- **KKT / saddle-point optimality conditions (Equation (17))**:
$\nu^\star \in \partial f(d^\star)$, $-\nu^\star \in \partial g(z^\star)$, and
$d^\star = z^\star$. -/
@[expose] def IsCmdpKKTPair (M : ConstrainedMDP S A)
    (dStar zStar νStar : StateActionSpace S A) : Prop :=
  νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A))
      (cmdpPrimalF M.toTabularMDP) dStar ∧
    -νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A)) (cmdpPrimalG M) zStar ∧
    dStar = zStar

/-- Definitional unfolding of `IsCmdpKKTPair`. -/
lemma isCmdpKKTPair_def (M : ConstrainedMDP S A)
    (dStar zStar νStar : StateActionSpace S A) :
    IsCmdpKKTPair M dStar zStar νStar ↔
      νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A))
          (cmdpPrimalF M.toTabularMDP) dStar ∧
        -νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A)) (cmdpPrimalG M) zStar ∧
        dStar = zStar :=
  Iff.rfl

/-- Simp characterization of `IsCmdpKKTPair`. -/
@[simp]
lemma isCmdpKKTPair_iff (M : ConstrainedMDP S A)
    (dStar zStar νStar : StateActionSpace S A) :
    IsCmdpKKTPair M dStar zStar νStar ↔
      νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A))
          (cmdpPrimalF M.toTabularMDP) dStar ∧
        -νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A)) (cmdpPrimalG M) zStar ∧
        dStar = zStar :=
  Iff.rfl

/-- Any KKT primal-dual triple $(d^\star, z^\star, \nu^\star)$ yields a CMDP optimal occupancy
measure $d^\star \in \mathcal{C} \cap \mathcal{D}$. -/
theorem isCmdpOptimalOccupancy_of_isCmdpKKTPair (M : ConstrainedMDP S A)
    {dStar zStar νStar : StateActionSpace S A}
    (hkkt : IsCmdpKKTPair M dStar zStar νStar) :
    IsCmdpOptimalOccupancy M dStar := by
  rcases hkkt with ⟨hf, hg, rfl⟩
  have hdD : dStar ∈ occupancySet M.toTabularMDP := by
    by_contra hnot
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hf
      (cmdpPrimalF_of_notMem M.toTabularMDP hnot)
  have hdC : dStar ∈ M.C := by
    by_contra hnot
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hg (cmdpPrimalG_of_notMem M hnot)
  have hmin := MonotoneOperator.isMinOn_add_of_subdifferential_pair
    (isProper_cmdpPrimalF M.toTabularMDP) (isProper_cmdpPrimalG M) hf hg
  refine ⟨⟨hdC, hdD⟩, fun d hd ↦ ?_⟩
  have hle := isMinOn_univ_iff.mp hmin d
  simp only [cmdpPrimalF_add_cmdpPrimalG_eq] at hle
  have hmemStar : dStar ∈ M.C ∩ occupancySet M.toTabularMDP := ⟨hdC, hdD⟩
  classical
  simp only [hmemStar, hd, ↓reduceIte, EReal.coe_le_coe_iff] at hle
  exact hle

private lemma normalCone_of_active_cone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {a : ι → H} {b c : ι → ℝ} {p : H}
    (hc : ∀ i, 0 ≤ c i) (hact : ∀ i, ⟪a i, p⟫_ℝ < b i → c i = 0) (hp : ∀ i, ⟪a i, p⟫_ℝ ≤ b i)
    {d : H} (hd : ∀ i, ⟪a i, d⟫_ℝ ≤ b i) :
    ⟪∑ i : ι, c i • a i, d - p⟫_ℝ ≤ 0 := by
  rw [sum_inner]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [real_inner_smul_left]
  rcases eq_or_lt_of_le (hp i) with heq | hlt
  · have hdiff : ⟪a i, d - p⟫_ℝ ≤ 0 := by
      rw [inner_sub_right]
      linarith [hd i]
    exact mul_nonpos_of_nonneg_of_nonpos (hc i) hdiff
  · rw [hact i hlt, zero_mul]

private lemma mem_subdifferential_cmdpPrimalF_of_normal {M : ConstrainedMDP S A}
    {dStar u : StateActionSpace S A} (hdStar : dStar ∈ occupancySet M.toTabularMDP)
    (hu : ∀ d ∈ occupancySet M.toTabularMDP, ⟪u, d - dStar⟫_ℝ ≤ 0) :
    costVec M.toTabularMDP + u ∈
      TauCeti.subdifferential (innerₗ (StateActionSpace S A))
        (cmdpPrimalF M.toTabularMDP) dStar := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨(isProper_cmdpPrimalF M.toTabularMDP).ne_bot dStar,
    by rw [cmdpPrimalF_of_mem _ hdStar]; exact EReal.coe_ne_top _, fun d ↦ ?_⟩
  by_cases hd : d ∈ occupancySet M.toTabularMDP
  · rw [cmdpPrimalF_of_mem _ hdStar, cmdpPrimalF_of_mem _ hd, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_right,
      real_inner_comm (costVec M.toTabularMDP) (d - dStar), inner_sub_right,
      real_inner_comm u (d - dStar)]
    linarith [hu d hd]
  · rw [cmdpPrimalF_of_notMem _ hd]
    exact le_top

private lemma mem_subdifferential_cmdpPrimalG_of_normal {M : ConstrainedMDP S A}
    {dStar v : StateActionSpace S A} (hdStar : dStar ∈ M.C)
    (hv : ∀ z ∈ M.C, ⟪v, z - dStar⟫_ℝ ≤ 0) :
    v ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A)) (cmdpPrimalG M) dStar := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨(isProper_cmdpPrimalG M).ne_bot dStar,
    by rw [cmdpPrimalG_of_mem _ hdStar]; exact EReal.zero_ne_top, fun z ↦ ?_⟩
  by_cases hz : z ∈ M.C
  · rw [cmdpPrimalG_of_mem _ hdStar, cmdpPrimalG_of_mem _ hz, zero_add, innerₗ_apply_apply,
      real_inner_comm, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact hv z hz
  · rw [cmdpPrimalG_of_notMem _ hz]
    exact le_top

private lemma convex_epigraph_translate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (x₀ : E) {φ : E → EReal}
    (hφ : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) :
    Convex ℝ {p : W × ℝ | φ (x₀ + (p.1 : E)) ≤ p.2} := by
  rintro ⟨u₁, r₁⟩ hp₁ ⟨u₂, r₂⟩ hp₂ a b ha hb hab
  have hshift : (x₀ + ((a • u₁ + b • u₂ : W) : E), a * r₁ + b * r₂) =
      a • (x₀ + (u₁ : E), r₁) + b • (x₀ + (u₂ : E), r₂) := by
    refine Prod.ext ?_ (by simp [smul_eq_mul])
    simp only [Prod.fst_add, Prod.smul_fst, Submodule.coe_add, Submodule.coe_smul_of_tower,
      smul_add]
    conv_lhs => rw [← one_smul ℝ x₀, ← hab, add_smul]
    abel
  have hp₁' : (x₀ + (u₁ : E), r₁) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := hp₁
  have hp₂' : (x₀ + (u₂ : E), r₂) ∈ {p : E × ℝ | φ p.1 ≤ p.2} := hp₂
  have hmem := hφ hp₁' hp₂' ha hb hab
  rw [← hshift] at hmem
  exact hmem

private lemma exists_kkt_case_i (M : ConstrainedMDP S A)
    (h1 : (occupancySet M.toTabularMDP ∩ intrinsicInterior ℝ M.C).Nonempty) :
    ∃ dStar νStar : StateActionSpace S A,
      IsCmdpKKTPair M dStar dStar νStar ∧ IsCmdpOptimalOccupancy M dStar := by
  classical
  obtain ⟨x₀, hx₀D, hx₀C⟩ := h1
  have hfeas : (M.C ∩ occupancySet M.toTabularMDP).Nonempty :=
    ⟨x₀, intrinsicInterior_subset hx₀C, hx₀D⟩
  obtain ⟨dStar, hdStar_opt⟩ := exists_isCmdpOptimalOccupancy M hfeas
  have hdStarC : dStar ∈ M.C := hdStar_opt.1.1
  have hdStarD : dStar ∈ occupancySet M.toTabularMDP := hdStar_opt.1.2
  let S_aff : AffineSubspace ℝ (StateActionSpace S A) := affineSpan ℝ M.C
  let W : Submodule ℝ (StateActionSpace S A) := S_aff.direction
  have hx₀_aff : x₀ ∈ S_aff := subset_affineSpan ℝ M.C (intrinsicInterior_subset hx₀C)
  have hdStar_aff : dStar ∈ S_aff := subset_affineSpan ℝ M.C hdStarC
  let uStar : W := ⟨dStar - x₀, by
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hdStar_aff hx₀_aff⟩
  let f_W : W → EReal := fun u ↦ cmdpPrimalF M.toTabularMDP (x₀ + (u : StateActionSpace S A))
  let g_W : W → EReal := fun u ↦ cmdpPrimalG M (x₀ + (u : StateActionSpace S A))
  have hfW_bot : ∀ u : W, f_W u ≠ ⊥ := fun _ ↦ (isProper_cmdpPrimalF M.toTabularMDP).ne_bot _
  have hgW_bot : ∀ u : W, g_W u ≠ ⊥ := fun _ ↦ (isProper_cmdpPrimalG M).ne_bot _
  have hfW_conv : Convex ℝ {p : W × ℝ | f_W p.1 ≤ p.2} :=
    convex_epigraph_translate W x₀ (convex_epigraph_cmdpPrimalF M.toTabularMDP)
  have hgW_conv : Convex ℝ {p : W × ℝ | g_W p.1 ≤ p.2} :=
    convex_epigraph_translate W x₀ (convex_epigraph_cmdpPrimalG M)
  have hU_nhds : {u : W | x₀ + (u : StateActionSpace S A) ∈ M.C} ∈ 𝓝 (0 : W) := by
    obtain ⟨y, hy_int, hy_eq⟩ := mem_intrinsicInterior.mp hx₀C
    let φ : W → S_aff := fun u ↦ ⟨x₀ + (u : StateActionSpace S A), by
      have hv : (u : StateActionSpace S A) +ᵥ x₀ ∈ S_aff :=
        AffineSubspace.vadd_mem_of_mem_direction u.2 hx₀_aff
      simpa [vadd_eq_add, add_comm] using hv⟩
    have hφ_cont : Continuous φ :=
      (continuous_const.add continuous_subtype_val).subtype_mk _
    have hφ0 : φ 0 = y := Subtype.ext (by simp [φ, hy_eq])
    refine Filter.mem_of_superset
      (hφ_cont.continuousAt.preimage_mem_nhds (hφ0 ▸ isOpen_interior.mem_nhds hy_int)) ?_
    intro u hu
    exact interior_subset (s := (Subtype.val : S_aff → StateActionSpace S A) ⁻¹' M.C) hu
  have hqual : TauCeti.HasFenchelQualification f_W g_W (ContinuousLinearMap.id ℝ W) := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨hfW_bot, hgW_bot, 0, {u : W | x₀ + (u : StateActionSpace S A) ∈ M.C}, 0, ?_, ?_, ?_⟩
    · simpa using hU_nhds
    · simp only [f_W, Submodule.coe_zero, add_zero, cmdpPrimalF_of_mem _ hx₀D]
      exact EReal.coe_ne_top _
    · intro u hu
      simp only [g_W, cmdpPrimalG_of_mem _ hu, EReal.coe_zero, le_rfl]
  have hx₀_uStar : x₀ + (uStar : StateActionSpace S A) = dStar := by
    dsimp only [uStar]
    exact add_sub_cancel x₀ dStar
  have hzero_sub : (0 : StrongDual ℝ W) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (f_W + g_W) uStar := by
    rw [TauCeti.mem_subdifferential_iff]
    have hfg_uStar : (f_W + g_W) uStar = (⟪costVec M.toTabularMDP, dStar⟫_ℝ : EReal) := by
      change f_W uStar + g_W uStar = _
      simp only [f_W, g_W, hx₀_uStar, cmdpPrimalF_add_cmdpPrimalG_eq]
      rw [ite_eq_left ⟨hdStarC, hdStarD⟩]
    refine ⟨by rw [hfg_uStar]; exact EReal.coe_ne_bot _,
      by rw [hfg_uStar]; exact EReal.coe_ne_top _, fun u ↦ ?_⟩
    rw [TauCeti.strongDualPairing_apply, zero_apply, EReal.coe_zero, add_zero, hfg_uStar]
    change _ ≤ f_W u + g_W u
    dsimp only [f_W, g_W]
    rw [cmdpPrimalF_add_cmdpPrimalG_eq]
    split_ifs with hu_feas
    · rw [EReal.coe_le_coe_iff]
      exact hdStar_opt.2 _ hu_feas
    · exact le_top
  rw [Pi.add_def] at hzero_sub
  rw [hqual.subdifferential_add_eq hfW_conv hgW_conv uStar, Set.mem_add] at hzero_sub
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hsumℓ⟩ := hzero_sub
  have hℓ₂_eq : ℓ₂ = -ℓ₁ := eq_neg_of_add_eq_zero_right hsumℓ
  rw [hℓ₂_eq, TauCeti.strongDualPairing_def] at hℓ₂
  rw [TauCeti.strongDualPairing_def] at hℓ₁
  let νW : W := (InnerProductSpace.toDual ℝ W).symm ℓ₁
  have hνW_eq : InnerProductSpace.toDual ℝ W νW = ℓ₁ :=
    (InnerProductSpace.toDual ℝ W).apply_symm_apply ℓ₁
  have hsub_fW : νW ∈ TauCeti.subdifferential (innerₗ W) f_W uStar := by
    rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff, hνW_eq]
    exact hℓ₁
  have hsub_gW : -νW ∈ TauCeti.subdifferential (innerₗ W) g_W uStar := by
    rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff, map_neg, hνW_eq]
    exact hℓ₂
  have hnormal_aff : ∀ d ∈ occupancySet M.toTabularMDP ∩ S_aff,
      ⟪(νW : StateActionSpace S A) - costVec M.toTabularMDP, d - dStar⟫_ℝ ≤ 0 := by
    rintro d ⟨hdD, hd_aff⟩
    let u : W := ⟨d - x₀, by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hd_aff hx₀_aff⟩
    have hx₀_u : x₀ + (u : StateActionSpace S A) = d := add_sub_cancel x₀ d
    have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ W) hsub_fW u
    simp only [f_W, hx₀_u, hx₀_uStar, cmdpPrimalF_of_mem _ hdStarD, cmdpPrimalF_of_mem _ hdD,
      innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    have hdiff : ((u - uStar : W) : StateActionSpace S A) = d - dStar := by simp [u, uStar]
    have hinner : ⟪u - uStar, νW⟫_ℝ = ⟪d - dStar, (νW : StateActionSpace S A)⟫_ℝ := by
      rw [W.coe_inner, hdiff]
    rw [hinner, real_inner_comm _ (d - dStar)] at hineq
    simp only [inner_sub_left, inner_sub_right] at hineq ⊢
    linarith
  let b := stdOrthonormalBasis ℝ Wᗮ
  have hS_aff_iff : ∀ d : StateActionSpace S A,
      d ∈ S_aff ↔ ∀ i : Fin (Module.finrank ℝ Wᗮ), ⟪(b i : StateActionSpace S A), d - x₀⟫_ℝ =
        0 := by
    intro d
    constructor
    · intro hd_aff i
      have hd_W : d - x₀ ∈ W := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hd_aff hx₀_aff
      exact (W.mem_orthogonal' (b i)).mp (b i).2 (d - x₀) hd_W
    · intro hcoord
      let p : Wᗮ := ⟨(d - x₀) - W.starProjection (d - x₀),
        W.sub_starProjection_mem_orthogonal (d - x₀)⟩
      have hp_zero : ∀ i, ⟪b i, p⟫_ℝ = 0 := by
        intro i
        rw [Wᗮ.coe_inner]
        change ⟪(b i : StateActionSpace S A), (d - x₀) - W.starProjection (d - x₀)⟫_ℝ = 0
        rw [inner_sub_right, hcoord i, zero_sub, neg_eq_zero]
        exact (W.mem_orthogonal' (b i)).mp (b i).2 _ (W.starProjection_apply_mem _)
      have hp0 : p = 0 := b.repr.injective (by
        ext i
        simp only [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.zero_apply]
        exact hp_zero i)
      have hW_mem : d - x₀ ∈ W := by
        have hsub0 : (d - x₀) - W.starProjection (d - x₀) = 0 := congrArg Subtype.val hp0
        rw [sub_eq_zero.mp hsub0]
        exact W.starProjection_apply_mem _
      have hv : (d - x₀) +ᵥ x₀ ∈ S_aff :=
        AffineSubspace.vadd_mem_of_mem_direction hW_mem hx₀_aff
      simpa [vadd_eq_add] using hv
  obtain ⟨mD, aD, bD, hD_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp
    (occupancySet_isConvexPolyhedron M.toTabularMDP)
  let k := Module.finrank ℝ Wᗮ
  let a : Fin mD ⊕ Fin k ⊕ Fin k → StateActionSpace S A :=
    Sum.elim aD (Sum.elim (fun i ↦ (b i : StateActionSpace S A))
      (fun i ↦ -(b i : StateActionSpace S A)))
  let β : Fin mD ⊕ Fin k ⊕ Fin k → ℝ :=
    Sum.elim bD (Sum.elim (fun i ↦ ⟪(b i : StateActionSpace S A), x₀⟫_ℝ)
      (fun i ↦ ⟪-(b i : StateActionSpace S A), x₀⟫_ℝ))
  have hpoly_iff : ∀ d : StateActionSpace S A,
      (∀ idx, ⟪a idx, d⟫_ℝ ≤ β idx) ↔ d ∈ occupancySet M.toTabularMDP ∩ S_aff := by
    intro d
    rw [Set.mem_inter_iff, hD_eq, Set.mem_ofPred_eq, SetLike.mem_coe, hS_aff_iff]
    simp only [a, β, Sum.forall, Sum.elim_inl, Sum.elim_inr, inner_neg_left, neg_le_neg_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun i ↦ ?_⟩
      rw [inner_sub_right]
      linarith [h2 i, h3 i]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h2 i
        rw [inner_sub_right] at hi
        linarith
      · have hi := h2 i
        rw [inner_sub_right] at hi
        linarith
  obtain ⟨c, hc_nn, hc_act, hcone⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a β
    ((hpoly_iff dStar).mpr ⟨hdStarD, hdStar_aff⟩)
    (fun y hy ↦ hnormal_aff y ((hpoly_iff y).mp hy))
  let uD : StateActionSpace S A := ∑ j : Fin mD, c (Sum.inl j) • aD j
  let wPerp : StateActionSpace S A :=
    ∑ i : Fin k, c (Sum.inr (Sum.inl i)) • (b i : StateActionSpace S A) +
      ∑ i : Fin k, c (Sum.inr (Sum.inr i)) • (-(b i : StateActionSpace S A))
  have hsplit_v : (νW : StateActionSpace S A) - costVec M.toTabularMDP = uD + wPerp := by
    rw [hcone, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hwPerp_mem : wPerp ∈ Wᗮ := by
    refine Wᗮ.add_mem (Wᗮ.sum_mem fun i _ ↦ Wᗮ.smul_mem _ (b i).2)
      (Wᗮ.sum_mem fun i _ ↦ Wᗮ.smul_mem _ (Wᗮ.neg_mem (b i).2))
  have huD_normal : ∀ d ∈ occupancySet M.toTabularMDP, ⟪uD, d - dStar⟫_ℝ ≤ 0 := by
    intro d hd
    exact normalCone_of_active_cone (fun j ↦ hc_nn (Sum.inl j))
      (fun j hj ↦ hc_act (Sum.inl j) hj)
      (by simpa [a, β, hD_eq] using hdStarD) (by simpa [a, β, hD_eq] using hd)
  let νStar : StateActionSpace S A := costVec M.toTabularMDP + uD
  have hνStar_alt : νStar = (νW : StateActionSpace S A) - wPerp := by
    dsimp only [νStar]
    rw [eq_sub_iff_add_eq, show costVec M.toTabularMDP + uD + wPerp =
      costVec M.toTabularMDP + (uD + wPerp) by abel, ← hsplit_v]
    abel
  have hsub_f : νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A))
      (cmdpPrimalF M.toTabularMDP) dStar :=
    mem_subdifferential_cmdpPrimalF_of_normal hdStarD huD_normal
  have hsub_g : -νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A))
      (cmdpPrimalG M) dStar := by
    refine mem_subdifferential_cmdpPrimalG_of_normal hdStarC fun z hzC ↦ ?_
    have hz_aff : z ∈ S_aff := subset_affineSpan ℝ M.C hzC
    let u : W := ⟨z - x₀, by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz_aff hx₀_aff⟩
    have hx₀_u : x₀ + (u : StateActionSpace S A) = z := add_sub_cancel x₀ z
    have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ W) hsub_gW u
    simp only [g_W, hx₀_u, hx₀_uStar, cmdpPrimalG_of_mem _ hdStarC, cmdpPrimalG_of_mem _ hzC,
      zero_add, innerₗ_apply_apply] at hineq
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hineq
    have hdiff : ((u - uStar : W) : StateActionSpace S A) = z - dStar := by simp [u, uStar]
    have hinner : ⟪u - uStar, -νW⟫_ℝ = ⟪-(νW : StateActionSpace S A), z - dStar⟫_ℝ := by
      rw [W.coe_inner]
      change ⟪((u - uStar : W) : StateActionSpace S A), -(νW : StateActionSpace S A)⟫_ℝ = _
      rw [hdiff, real_inner_comm]
    rw [hinner] at hineq
    have hperp : ⟪wPerp, z - dStar⟫_ℝ = 0 := by
      have hzd : z - dStar ∈ W := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz_aff hdStar_aff
      exact (W.mem_orthogonal' wPerp).mp hwPerp_mem (z - dStar) hzd
    rw [hνStar_alt, show -((νW : StateActionSpace S A) - wPerp) =
        -(νW : StateActionSpace S A) + wPerp by abel, inner_add_left, hperp, add_zero]
    exact hineq
  exact ⟨dStar, νStar, ⟨hsub_f, hsub_g, rfl⟩, hdStar_opt⟩

private lemma exists_kkt_case_ii (M : ConstrainedMDP S A)
    (hpolyC : TauCeti.IsConvexPolyhedron M.C)
    (hne : (occupancySet M.toTabularMDP ∩ M.C).Nonempty) :
    ∃ dStar νStar : StateActionSpace S A,
      IsCmdpKKTPair M dStar dStar νStar ∧ IsCmdpOptimalOccupancy M dStar := by
  classical
  have hfeas : (M.C ∩ occupancySet M.toTabularMDP).Nonempty := by
    rwa [Set.inter_comm]
  obtain ⟨dStar, hdStar_opt⟩ := exists_isCmdpOptimalOccupancy M hfeas
  have hdStarC : dStar ∈ M.C := hdStar_opt.1.1
  have hdStarD : dStar ∈ occupancySet M.toTabularMDP := hdStar_opt.1.2
  obtain ⟨mD, aD, bD, hD_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp
    (occupancySet_isConvexPolyhedron M.toTabularMDP)
  obtain ⟨mC, aC, bC, hC_eq⟩ :=
    TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hpolyC
  let a : Fin mD ⊕ Fin mC → StateActionSpace S A := Sum.elim aD aC
  let b : Fin mD ⊕ Fin mC → ℝ := Sum.elim bD bC
  have hpoly_iff : ∀ d : StateActionSpace S A,
      (∀ idx, ⟪a idx, d⟫_ℝ ≤ b idx) ↔ d ∈ M.C ∩ occupancySet M.toTabularMDP := by
    intro d
    rw [Set.mem_inter_iff, hC_eq, hD_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [a, b, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_comm]
  have hnormal : ∀ y : StateActionSpace S A, (∀ idx, ⟪a idx, y⟫_ℝ ≤ b idx) →
      ⟪-costVec M.toTabularMDP, y - dStar⟫_ℝ ≤ 0 := by
    intro y hy
    have hopt := hdStar_opt.2 y ((hpoly_iff y).mp hy)
    rw [inner_neg_left, inner_sub_right]
    linarith
  obtain ⟨c, hc_nn, hc_act, hcone⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a b
    ((hpoly_iff dStar).mpr ⟨hdStarC, hdStarD⟩) hnormal
  let uD : StateActionSpace S A := ∑ i : Fin mD, c (Sum.inl i) • aD i
  let uC : StateActionSpace S A := ∑ j : Fin mC, c (Sum.inr j) • aC j
  have hsplit : -costVec M.toTabularMDP = uD + uC := by
    rw [hcone, Fintype.sum_sum_type]
    rfl
  have huD_normal : ∀ d ∈ occupancySet M.toTabularMDP, ⟪uD, d - dStar⟫_ℝ ≤ 0 := by
    intro d hd
    exact normalCone_of_active_cone (fun i ↦ hc_nn (Sum.inl i))
      (fun i hi ↦ hc_act (Sum.inl i) hi)
      (by simpa [a, b, hD_eq] using hdStarD) (by simpa [a, b, hD_eq] using hd)
  have huC_normal : ∀ z ∈ M.C, ⟪uC, z - dStar⟫_ℝ ≤ 0 := by
    intro z hz
    exact normalCone_of_active_cone (fun j ↦ hc_nn (Sum.inr j))
      (fun j hj ↦ hc_act (Sum.inr j) hj)
      (by simpa [a, b, hC_eq] using hdStarC) (by simpa [a, b, hC_eq] using hz)
  let νStar : StateActionSpace S A := costVec M.toTabularMDP + uD
  have hνStar_neg : -νStar = uC := by
    dsimp only [νStar]
    have h1 : costVec M.toTabularMDP + uD + uC = 0 := by
      rw [add_assoc, ← hsplit, add_neg_cancel]
    exact neg_eq_of_add_eq_zero_right h1
  refine ⟨dStar, νStar, ⟨mem_subdifferential_cmdpPrimalF_of_normal hdStarD huD_normal, ?_, rfl⟩,
    hdStar_opt⟩
  rw [hνStar_neg]
  exact mem_subdifferential_cmdpPrimalG_of_normal hdStarC huC_normal

private lemma mem_fixedPoints_exactOsCmdpStep_of_kkt (M : ConstrainedMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) {dStar νStar : StateActionSpace S A}
    (hkkt : IsCmdpKKTPair M dStar dStar νStar) :
    dStar + (σ : ℝ) • νStar ∈ Function.fixedPoints (exactOsCmdpStep M σ) :=
  MonotoneOperator.mem_fixedPoints_proxDouglasRachfordOp_of_subdifferential_pair
    (isProper_cmdpPrimalF M.toTabularMDP) (convex_epigraph_cmdpPrimalF M.toTabularMDP)
    (lowerSemicontinuous_cmdpPrimalF M.toTabularMDP) (isProper_cmdpPrimalG M)
    (convex_epigraph_cmdpPrimalG M) (lowerSemicontinuous_cmdpPrimalG M) hσ hkkt.1 hkkt.2.1

private lemma mem_fixedPoints_exactOsCmdpStep_of_eq (M : ConstrainedMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) {wStar dStar νStar : StateActionSpace S A}
    (hd_eq : dStar = TauCeti.proximalMap (cmdpPrimalF M.toTabularMDP) σ wStar)
    (hν_eq : νStar = (σ : ℝ)⁻¹ • (wStar - dStar))
    (hf : νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A))
      (cmdpPrimalF M.toTabularMDP) dStar)
    (hg : -νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace S A)) (cmdpPrimalG M) dStar) :
    wStar ∈ Function.fixedPoints (exactOsCmdpStep M σ) :=
  (MonotoneOperator.mem_fixedPoints_proxDouglasRachfordOp_iff
    (isProper_cmdpPrimalF M.toTabularMDP) (convex_epigraph_cmdpPrimalF M.toTabularMDP)
    (lowerSemicontinuous_cmdpPrimalF M.toTabularMDP) (isProper_cmdpPrimalG M)
    (convex_epigraph_cmdpPrimalG M) (lowerSemicontinuous_cmdpPrimalG M) hσ wStar).mpr
      ⟨dStar, νStar, hd_eq, hν_eq, hf, hg⟩

/-- Under Assumption 1, there exists a CMDP KKT primal-dual pair $(d^\star, \nu^\star)$ with
$d^\star$ optimal for the CMDP. -/
theorem exists_isCmdpKKTPair_of_assumption1 (M : ConstrainedMDP S A)
    (h : HasFeasibleConstraintQualification M) :
    ∃ dStar νStar : StateActionSpace S A,
      IsCmdpKKTPair M dStar dStar νStar ∧ IsCmdpOptimalOccupancy M dStar := by
  rcases h with h1 | ⟨hpolyC, hne⟩
  · exact exists_kkt_case_i M h1
  · exact exists_kkt_case_ii M hpolyC hne

/-- Under Assumption 1 and $\sigma > 0$, the exact Douglas–Rachford operator `exactOsCmdpStep M σ`
admits at least one fixed point. -/
theorem exists_fixedPoint_exactOsCmdpStep_of_assumption1 (M : ConstrainedMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (h : HasFeasibleConstraintQualification M) :
    (Function.fixedPoints (exactOsCmdpStep M σ)).Nonempty := by
  obtain ⟨dStar, νStar, hkkt, _⟩ := exists_isCmdpKKTPair_of_assumption1 M h
  exact ⟨dStar + (σ : ℝ) • νStar, mem_fixedPoints_exactOsCmdpStep_of_kkt M hσ hkkt⟩

end KKTOptimality

/-! ### Feasible Convergence of Relaxed, Exact, and Inexact OS-CMDP -/

section FeasibleConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- **Section V convergence (summable inexact QRPI with relaxation $\omega \in (0, 2)$)**:
under Assumption 1, if $w_{k+1} = w_k + \omega (\mathbb{P}_{\mathcal{C}}(2 d_k - w_k) - d_k)$
uses inexact primal outputs $d_k$ whose errors $e_k = \|d_k - \mathrm{prox}_{\sigma f}(w_k)\|$
satisfy $\sum_{k=0}^\infty e_k < \infty$, then $(w_k, d_k, z_k, \nu_k)$ converges to a fixed
point $w^\star$ and a CMDP KKT optimal triple $(d^\star, d^\star, \nu^\star)$. -/
theorem prop_inexact_qrpi_convergence (M : ConstrainedMDP S A)
    (h : HasFeasibleConstraintQualification M)
    {σ : ℝ≥0} (hσ : 0 < σ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (w dIn : ℕ → StateActionSpace S A)
    (hw_rec : ∀ k, w (k + 1) = w k + ω • (constraintProj M ((2 : ℝ) • dIn k - w k) - dIn k))
    (he_sum : Summable (fun k ↦ ‖dIn k - exactPrimalShadow M σ (w k)‖)) :
    let zIn : ℕ → StateActionSpace S A := fun k ↦ constraintProj M ((2 : ℝ) • dIn k - w k)
    let νIn : ℕ → StateActionSpace S A := fun k ↦ dualIterate σ (w k) (dIn k)
    ∃ wStar dStar νStar : StateActionSpace S A,
      wStar ∈ Function.fixedPoints (exactOsCmdpStep M σ) ∧ IsCmdpKKTPair M dStar dStar νStar ∧
      IsCmdpOptimalOccupancy M dStar ∧ Tendsto w atTop (𝓝 wStar) ∧
      Tendsto dIn atTop (𝓝 dStar) ∧ Tendsto zIn atTop (𝓝 dStar) ∧
      Tendsto νIn atTop (𝓝 νStar) := by
  obtain ⟨d₀, ν₀, hkkt₀, _⟩ := exists_isCmdpKKTPair_of_assumption1 M h
  have hlip_proj : LipschitzWith 1 (constraintProj M) := by
    have heq : constraintProj M = TauCeti.proximalMap (cmdpPrimalG M) σ := by
      funext u
      exact (proximalMap_cmdpPrimalG_eq_constraintProj M hσ u).symm
    rw [heq]
    exact TauCeti.lipschitzWith_proximalMap (isProper_cmdpPrimalG M)
      (convex_epigraph_cmdpPrimalG M) (lowerSemicontinuous_cmdpPrimalG M) hσ
  have hz_lip : ∀ k,
      ‖constraintProj M ((2 : ℝ) • dIn k - w k) - exactProjShadow M σ (w k)‖ ≤
        2 * ‖dIn k - exactPrimalShadow M σ (w k)‖ := by
    intro k
    have hdist := hlip_proj.dist_le_mul ((2 : ℝ) • dIn k - w k)
      ((2 : ℝ) • exactPrimalShadow M σ (w k) - w k)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hdist
    have harg : ((2 : ℝ) • dIn k - w k) - ((2 : ℝ) • exactPrimalShadow M σ (w k) - w k) =
        (2 : ℝ) • (dIn k - exactPrimalShadow M σ (w k)) := by
      module
    rw [harg, norm_smul, Real.norm_of_nonneg (by positivity)] at hdist
    exact hdist
  have herr_outer : ∀ k,
      ‖w (k + 1) - MonotoneOperator.relaxedProxDouglasRachfordOp
          (cmdpPrimalF M.toTabularMDP) (cmdpPrimalG M) σ ω (w k)‖ ≤
        (3 * ω) * ‖dIn k - exactPrimalShadow M σ (w k)‖ := by
    intro k
    have hstep : MonotoneOperator.relaxedProxDouglasRachfordOp
          (cmdpPrimalF M.toTabularMDP) (cmdpPrimalG M) σ ω (w k) =
        w k + ω • (exactProjShadow M σ (w k) - exactPrimalShadow M σ (w k)) :=
      relaxedOsCmdpStep_eq_update M hσ ω (w k)
    rw [hw_rec k, hstep]
    have hdiff : (w k + ω • (constraintProj M ((2 : ℝ) • dIn k - w k) - dIn k)) -
          (w k + ω • (exactProjShadow M σ (w k) - exactPrimalShadow M σ (w k))) =
        ω • ((constraintProj M ((2 : ℝ) • dIn k - w k) - exactProjShadow M σ (w k)) -
          (dIn k - exactPrimalShadow M σ (w k))) := by
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hω0.le]
    have htri := norm_sub_le (constraintProj M ((2 : ℝ) • dIn k - w k) - exactProjShadow M σ (w k))
      (dIn k - exactPrimalShadow M σ (w k))
    have hsum_le := add_le_add_right (hz_lip k) ‖dIn k - exactPrimalShadow M σ (w k)‖
    nlinarith [htri, hsum_le]
  obtain ⟨wStar, dStar, νStar, hw_lim, hd_lim, hz_lim, hν_lim, hd_eq, hν_eq,
      hsub_f, hsub_g, _⟩ :=
    MonotoneOperator.tendsto_inexact_relaxedProxDouglasRachford
      (isProper_cmdpPrimalF M.toTabularMDP)
      (convex_epigraph_cmdpPrimalF M.toTabularMDP)
      (lowerSemicontinuous_cmdpPrimalF M.toTabularMDP)
      (isProper_cmdpPrimalG M)
      (convex_epigraph_cmdpPrimalG M)
      (lowerSemicontinuous_cmdpPrimalG M)
      hσ hω0 hω2 ⟨d₀, ν₀, hkkt₀.1, hkkt₀.2.1⟩ (he_sum.mul_left (3 * ω)) herr_outer
  have hwStar_fix := mem_fixedPoints_exactOsCmdpStep_of_eq M hσ hd_eq hν_eq hsub_f hsub_g
  have hkkt : IsCmdpKKTPair M dStar dStar νStar := ⟨hsub_f, hsub_g, rfl⟩
  have hopt : IsCmdpOptimalOccupancy M dStar :=
    isCmdpOptimalOccupancy_of_isCmdpKKTPair M hkkt
  have he_lim : Tendsto (fun k ↦ ‖dIn k - exactPrimalShadow M σ (w k)‖) atTop (𝓝 0) :=
    he_sum.tendsto_atTop_zero
  have hd_diff_lim : Tendsto (fun k ↦ dIn k - exactPrimalShadow M σ (w k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr he_lim
  have hdIn_lim : Tendsto dIn atTop (𝓝 dStar) := by
    have heq : dIn =
        fun k ↦ (dIn k - exactPrimalShadow M σ (w k)) + exactPrimalShadow M σ (w k) := by
      funext k; abel
    rw [heq, show dStar = 0 + dStar by abel]
    exact hd_diff_lim.add hd_lim
  have hz_exact_lim : Tendsto (fun k ↦ exactProjShadow M σ (w k)) atTop (𝓝 dStar) := by
    have heq : (fun k ↦ exactProjShadow M σ (w k)) =
        fun k ↦ TauCeti.proximalMap (cmdpPrimalG M) σ
          ((2 : ℝ) • TauCeti.proximalMap (cmdpPrimalF M.toTabularMDP) σ (w k) - w k) := by
      funext k
      exact (proximalMap_cmdpPrimalG_eq_constraintProj M hσ _).symm
    rw [heq]
    exact hz_lim
  have hz_diff_lim :
      Tendsto (fun k ↦ constraintProj M ((2 : ℝ) • dIn k - w k) - exactProjShadow M σ (w k))
        atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun k ↦ norm_nonneg _) hz_lip ?_
    simpa only [mul_zero] using he_lim.const_mul 2
  have hzIn_lim :
      Tendsto (fun k ↦ constraintProj M ((2 : ℝ) • dIn k - w k)) atTop (𝓝 dStar) := by
    have heq : (fun k ↦ constraintProj M ((2 : ℝ) • dIn k - w k)) =
        fun k ↦ (constraintProj M ((2 : ℝ) • dIn k - w k) - exactProjShadow M σ (w k)) +
          exactProjShadow M σ (w k) := by
      funext k; abel
    rw [heq, show dStar = 0 + dStar by abel]
    exact hz_diff_lim.add hz_exact_lim
  have hνIn_lim : Tendsto (fun k ↦ dualIterate σ (w k) (dIn k)) atTop (𝓝 νStar) := by
    rw [hν_eq]
    exact (hw_lim.sub hdIn_lim).const_smul (σ : ℝ)⁻¹
  exact ⟨wStar, dStar, νStar, hwStar_fix, hkkt, hopt, hw_lim, hdIn_lim, hzIn_lim, hνIn_lim⟩

/-- **Section VI convergence (exact relaxed OS-CMDP with $\omega \in (0, 2)$)**: under Assumption 1,
for any $\sigma > 0$, $\omega \in (0, 2)$, and initial point $w_0$, the exact relaxed iterates
$(w_k, d_k, z_k, \nu_k)$ converge to $(w^\star, d^\star, d^\star, \nu^\star)$ where $w^\star$ is
a fixed point of `exactOsCmdpStep M σ`, $(d^\star, d^\star, \nu^\star)$ satisfies the KKT
conditions, and $d^\star$ is an optimal occupancy measure of `M`. -/
theorem prop_nominal_relaxed_convergence (M : ConstrainedMDP S A)
    (h : HasFeasibleConstraintQualification M)
    {σ : ℝ≥0} (hσ : 0 < σ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (w₀ : StateActionSpace S A) :
    let w : ℕ → StateActionSpace S A := relaxedOsCmdpIter M σ ω w₀
    let d : ℕ → StateActionSpace S A := fun k ↦ exactPrimalShadow M σ (w k)
    let z : ℕ → StateActionSpace S A := fun k ↦ exactProjShadow M σ (w k)
    let ν : ℕ → StateActionSpace S A := fun k ↦ dualIterate σ (w k) (d k)
    ∃ wStar dStar νStar : StateActionSpace S A,
      wStar ∈ Function.fixedPoints (exactOsCmdpStep M σ) ∧ IsCmdpKKTPair M dStar dStar νStar ∧
      IsCmdpOptimalOccupancy M dStar ∧ Tendsto w atTop (𝓝 wStar) ∧
      Tendsto d atTop (𝓝 dStar) ∧ Tendsto z atTop (𝓝 dStar) ∧ Tendsto ν atTop (𝓝 νStar) := by
  have hw_rec : ∀ k, relaxedOsCmdpIter M σ ω w₀ (k + 1) =
      relaxedOsCmdpIter M σ ω w₀ k +
        ω • (exactProjShadow M σ (relaxedOsCmdpIter M σ ω w₀ k) -
          exactPrimalShadow M σ (relaxedOsCmdpIter M σ ω w₀ k)) := by
    intro k
    exact (Function.iterate_succ_apply' (relaxedOsCmdpStep M σ ω) k w₀).trans
      (relaxedOsCmdpStep_eq_update M hσ ω _)
  have he_sum : Summable (fun k ↦
      ‖exactPrimalShadow M σ (relaxedOsCmdpIter M σ ω w₀ k) -
        exactPrimalShadow M σ (relaxedOsCmdpIter M σ ω w₀ k)‖) := by
    simp [summable_zero]
  exact prop_inexact_qrpi_convergence M h hσ hω0 hω2 (relaxedOsCmdpIter M σ ω w₀)
    (fun k ↦ exactPrimalShadow M σ (relaxedOsCmdpIter M σ ω w₀ k)) hw_rec he_sum

/-- **Proposition 2**: under Assumption 1 and
$\sigma > 0$, the exact unrelaxed OS-CMDP iterates ($\omega = 1$) converge to a primal-dual KKT
solution $(d^\star, d^\star, \nu^\star)$ with fixed governing vector $w^\star$. -/
theorem prop_nominal_exact_convergence (M : ConstrainedMDP S A)
    (h : HasFeasibleConstraintQualification M)
    {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : StateActionSpace S A) :
    let w : ℕ → StateActionSpace S A := exactOsCmdpIter M σ w₀
    let d : ℕ → StateActionSpace S A := fun k ↦ exactPrimalShadow M σ (w k)
    let z : ℕ → StateActionSpace S A := fun k ↦ exactProjShadow M σ (w k)
    let ν : ℕ → StateActionSpace S A := fun k ↦ dualIterate σ (w k) (d k)
    ∃ wStar dStar νStar : StateActionSpace S A,
      wStar ∈ Function.fixedPoints (exactOsCmdpStep M σ) ∧ IsCmdpKKTPair M dStar dStar νStar ∧
      IsCmdpOptimalOccupancy M dStar ∧ Tendsto w atTop (𝓝 wStar) ∧
      Tendsto d atTop (𝓝 dStar) ∧ Tendsto z atTop (𝓝 dStar) ∧ Tendsto ν atTop (𝓝 νStar) := by
  have hrel := prop_nominal_relaxed_convergence M h hσ zero_lt_one one_lt_two w₀
  have hw_eq : relaxedOsCmdpIter M σ 1 w₀ = exactOsCmdpIter M σ w₀ :=
    funext fun k ↦ (exactOsCmdpIter_eq_relaxed M σ w₀ k).symm
  simpa only [hw_eq] using hrel

/-- Any nonnegative sequence dominated by $C r^k$ with $r \in [0, 1)$ is summable. -/
lemma summable_of_le_mul_pow {e : ℕ → ℝ} {C r : ℝ} (he_nn : ∀ k, 0 ≤ e k)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hbd : ∀ k, e k ≤ C * r ^ k) :
    Summable e :=
  Summable.of_nonneg_of_le he_nn hbd ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

/-- **Geometric inexact QRPI convergence**: if an inexact outer trajectory uses `ℓ k + 1` QRPI
steps (via `qrpiIter`) whose primal error decays geometrically as $C r^k$ ($0 \le r < 1$),
then the entire outer sequence converges to a CMDP KKT optimal triple. -/
theorem prop_inexact_qrpi_iter_convergence_of_geometric_error [DecidableEq S]
    (M : ConstrainedMDP S A) (h : HasFeasibleConstraintQualification M)
    {σ : ℝ≥0} (hσ : 0 < σ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (w φInit : ℕ → StateActionSpace S A) (ℓ : ℕ → ℕ)
    (hw_rec : ∀ k,
      let dIn := (qrpiIter M.toTabularMDP σ (w k) (φInit k) (ℓ k)).2.2
      w (k + 1) = w k + ω • (constraintProj M ((2 : ℝ) • dIn - w k) - dIn))
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbd : ∀ k,
      ‖(qrpiIter M.toTabularMDP σ (w k) (φInit k) (ℓ k)).2.2 -
          exactPrimalShadow M σ (w k)‖ ≤ C * r ^ k) :
    let dIn : ℕ → StateActionSpace S A :=
      fun k ↦ (qrpiIter M.toTabularMDP σ (w k) (φInit k) (ℓ k)).2.2
    let zIn : ℕ → StateActionSpace S A := fun k ↦ constraintProj M ((2 : ℝ) • dIn k - w k)
    let νIn : ℕ → StateActionSpace S A := fun k ↦ dualIterate σ (w k) (dIn k)
    ∃ wStar dStar νStar : StateActionSpace S A,
      wStar ∈ Function.fixedPoints (exactOsCmdpStep M σ) ∧ IsCmdpKKTPair M dStar dStar νStar ∧
      IsCmdpOptimalOccupancy M dStar ∧ Tendsto w atTop (𝓝 wStar) ∧
      Tendsto dIn atTop (𝓝 dStar) ∧ Tendsto zIn atTop (𝓝 dStar) ∧
      Tendsto νIn atTop (𝓝 νStar) :=
  prop_inexact_qrpi_convergence M h hσ hω0 hω2 w
    (fun k ↦ (qrpiIter M.toTabularMDP σ (w k) (φInit k) (ℓ k)).2.2) hw_rec
    (summable_of_le_mul_pow (fun _ ↦ norm_nonneg _) hr0 hr1 hbd)

end FeasibleConvergence

/-! ### Non-Vacuity Witnesses (Case (i) and Case (ii)) -/

section NonVacuityWitnesses

private def twoStateBaseMDP : TabularMDP (Fin 2) Unit where
  P s _ := PMF.pure s
  c s _ := if s = 0 then 1 else 2
  γ := 1 / 2
  hγ_pos := by norm_num
  hγ_lt := by norm_num
  ρ := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]
    exact ENNReal.add_halves 1)

private def twoStateUniformOcc : StateActionSpace (Fin 2) Unit :=
  WithLp.toLp 2 (fun _ : Fin 2 × Unit ↦ (1 / 2 : ℝ))

private lemma twoStateUniformOcc_ne_zero : twoStateUniformOcc ≠ 0 := by
  intro h0
  have hcoord := congrFun (congrArg WithLp.ofLp h0) (0, ())
  simp [twoStateUniformOcc] at hcoord

private lemma twoStateUniformOcc_mem_occupancySet :
    twoStateUniformOcc ∈ occupancySet twoStateBaseMDP := by
  rw [mem_occupancySet_iff]
  refine ⟨fun _ ↦ by norm_num [twoStateUniformOcc], fun s' ↦ ?_⟩
  simp only [twoStateBaseMDP, twoStateUniformOcc, WithLp.ofLp_toLp, Fintype.univ_punit,
    Finset.sum_singleton, Fin.sum_univ_two, PMF.pure_apply, PMF.ofFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  fin_cases s' <;> norm_num

private lemma mem_occupancySet_twoStateBaseMDP_iff (d : StateActionSpace (Fin 2) Unit) :
    d ∈ occupancySet twoStateBaseMDP ↔ d = twoStateUniformOcc := by
  constructor
  · intro hd
    rw [mem_occupancySet_iff] at hd
    ext ⟨s', a'⟩
    have ha' : a' = () := rfl
    subst ha'
    have hbal := hd.2 s'
    simp only [twoStateBaseMDP, Fintype.univ_punit, Finset.sum_singleton, Fin.sum_univ_two,
      PMF.pure_apply, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at hbal
    fin_cases s' <;>
      · simp only [twoStateUniformOcc, WithLp.ofLp_toLp]
        norm_num at hbal ⊢
        linarith
  · rintro rfl
    exact twoStateUniformOcc_mem_occupancySet

private lemma mem_subdifferential_cmdpPrimalF_twoStateBaseMDP
    (ν : StateActionSpace (Fin 2) Unit) :
    ν ∈ TauCeti.subdifferential (innerₗ (StateActionSpace (Fin 2) Unit))
      (cmdpPrimalF twoStateBaseMDP) twoStateUniformOcc := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨(isProper_cmdpPrimalF _).ne_bot _,
    by rw [cmdpPrimalF_of_mem _ twoStateUniformOcc_mem_occupancySet]; exact EReal.coe_ne_top _,
    fun d ↦ ?_⟩
  by_cases hd : d ∈ occupancySet twoStateBaseMDP
  · rw [(mem_occupancySet_twoStateBaseMDP_iff d).mp hd, sub_self, innerₗ_apply_apply,
      inner_zero_left, EReal.coe_zero, add_zero]
  · rw [cmdpPrimalF_of_notMem _ hd]; exact le_top

/-- **Case (i) non-vacuity witness**: a 2-state, 1-action CMDP with unit Euclidean ball constraint
strictly containing the unique feasible occupancy $d^\star = (1/2, 1/2) \neq 0$, satisfying
Assumption 1 Case (i) and admitting non-degenerate KKT and fixed-point solutions. -/
def caseIConstrainedMDP : ConstrainedMDP (Fin 2) Unit where
  toTabularMDP := twoStateBaseMDP
  C := lpBallConstraintSet (2 : ℝ≥0∞) twoStateUniformOcc 1
  hC_nonempty := lpBallConstraintSet_nonempty 2 twoStateUniformOcc zero_le_one
  hC_closed := lpBallConstraintSet_isClosed 2 twoStateUniformOcc 1
  hC_convex := lpBallConstraintSet_convex 2 twoStateUniformOcc 1

/-- **Case (i) witness theorem**: `caseIConstrainedMDP` satisfies Assumption 1 Case (i),
and admits non-degenerate KKT optimal $d^\star \neq 0$ and fixed point $w^\star \neq 0$. -/
theorem caseI_witness :
    HasFeasibleConstraintQualification caseIConstrainedMDP ∧
      (occupancySet caseIConstrainedMDP.toTabularMDP ∩
        intrinsicInterior ℝ caseIConstrainedMDP.C).Nonempty ∧
      ∃ dStar νStar wStar : StateActionSpace (Fin 2) Unit,
        dStar ≠ 0 ∧ wStar ≠ 0 ∧
        wStar ∈ Function.fixedPoints (exactOsCmdpStep caseIConstrainedMDP 1) ∧
        IsCmdpKKTPair caseIConstrainedMDP dStar dStar νStar ∧
        IsCmdpOptimalOccupancy caseIConstrainedMDP dStar := by
  have hball_eq : caseIConstrainedMDP.C = Metric.closedBall twoStateUniformOcc 1 := by
    ext d
    change ‖WithLp.toLp (2 : ℝ≥0∞) (d.ofLp - twoStateUniformOcc.ofLp)‖ ≤ 1 ↔
      dist d twoStateUniformOcc ≤ 1
    rw [dist_eq_norm]
    rfl
  have hd_int : twoStateUniformOcc ∈ intrinsicInterior ℝ caseIConstrainedMDP.C := by
    refine interior_subset_intrinsicInterior ?_
    rw [hball_eq]
    exact mem_interior.mpr ⟨Metric.ball twoStateUniformOcc 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have h1 : (occupancySet caseIConstrainedMDP.toTabularMDP ∩
      intrinsicInterior ℝ caseIConstrainedMDP.C).Nonempty :=
    ⟨twoStateUniformOcc, twoStateUniformOcc_mem_occupancySet, hd_int⟩
  have hqual : HasFeasibleConstraintQualification caseIConstrainedMDP := Or.inl h1
  have hopt : IsCmdpOptimalOccupancy caseIConstrainedMDP twoStateUniformOcc := by
    refine ⟨⟨intrinsicInterior_subset hd_int, twoStateUniformOcc_mem_occupancySet⟩, fun d hd ↦ ?_⟩
    rw [(mem_occupancySet_twoStateBaseMDP_iff d).mp hd.2]
  have hsub_f0 := mem_subdifferential_cmdpPrimalF_twoStateBaseMDP 0
  have hsub_g0 : -(0 : StateActionSpace (Fin 2) Unit) ∈
      TauCeti.subdifferential (innerₗ (StateActionSpace (Fin 2) Unit))
        (cmdpPrimalG caseIConstrainedMDP) twoStateUniformOcc := by
    rw [neg_zero]
    refine mem_subdifferential_cmdpPrimalG_of_normal (intrinsicInterior_subset hd_int) ?_
    intro z _
    simp
  have hkkt : IsCmdpKKTPair caseIConstrainedMDP twoStateUniformOcc twoStateUniformOcc 0 :=
    ⟨hsub_f0, hsub_g0, rfl⟩
  have hw_fix :
      twoStateUniformOcc ∈ Function.fixedPoints (exactOsCmdpStep caseIConstrainedMDP 1) := by
    simpa only [smul_zero, add_zero] using
      mem_fixedPoints_exactOsCmdpStep_of_kkt caseIConstrainedMDP zero_lt_one hkkt
  refine ⟨hqual, h1, twoStateUniformOcc, 0, twoStateUniformOcc,
    twoStateUniformOcc_ne_zero, twoStateUniformOcc_ne_zero, hw_fix, hkkt, hopt⟩

/-- **Case (ii) non-vacuity witness**: a 2-state, 1-action CMDP with polytopic halfspace
constraint $\{d \mid d(0, ()) + d(1, ()) \le 1\}$ active at $d^\star = (1/2, 1/2) \neq 0$. -/
def caseIIConstrainedMDP : ConstrainedMDP (Fin 2) Unit where
  toTabularMDP := twoStateBaseMDP
  C := polytopicConstraintSet (S := Fin 2) (A := Unit) (nc := 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
  hC_nonempty := ⟨0, fun _ ↦ by simp⟩
  hC_closed := polytopicConstraintSet_isClosed _ _
  hC_convex := polytopicConstraintSet_convex _ _

/-- **Case (ii) witness theorem**: `caseIIConstrainedMDP` satisfies Assumption 1 Case (ii),
and admits non-degenerate KKT optimal $d^\star \neq 0$, nonzero multiplier $\nu^\star \neq 0$,
and fixed point $w^\star \neq 0$. -/
theorem caseII_witness :
    HasFeasibleConstraintQualification caseIIConstrainedMDP ∧
      TauCeti.IsConvexPolyhedron caseIIConstrainedMDP.C ∧
      (occupancySet caseIIConstrainedMDP.toTabularMDP ∩ caseIIConstrainedMDP.C).Nonempty ∧
      ∃ dStar νStar wStar : StateActionSpace (Fin 2) Unit,
        dStar ≠ 0 ∧ νStar ≠ 0 ∧ wStar ≠ 0 ∧
        wStar ∈ Function.fixedPoints (exactOsCmdpStep caseIIConstrainedMDP 1) ∧
        IsCmdpKKTPair caseIIConstrainedMDP dStar dStar νStar ∧
        IsCmdpOptimalOccupancy caseIIConstrainedMDP dStar := by
  have hpoly : TauCeti.IsConvexPolyhedron caseIIConstrainedMDP.C :=
    polytopicConstraintSet_isConvexPolyhedron _ _
  have hdC : twoStateUniformOcc ∈ caseIIConstrainedMDP.C := by
    change ∀ i : Fin 1, ∑ sa : Fin 2 × Unit, (1 : ℝ) * twoStateUniformOcc.ofLp sa ≤ 1
    intro _
    simp [twoStateUniformOcc]
  have hfeas : (occupancySet caseIIConstrainedMDP.toTabularMDP ∩ caseIIConstrainedMDP.C).Nonempty :=
    ⟨twoStateUniformOcc, twoStateUniformOcc_mem_occupancySet, hdC⟩
  have hqual : HasFeasibleConstraintQualification caseIIConstrainedMDP := Or.inr ⟨hpoly, hfeas⟩
  have hopt : IsCmdpOptimalOccupancy caseIIConstrainedMDP twoStateUniformOcc := by
    refine ⟨⟨hdC, twoStateUniformOcc_mem_occupancySet⟩, fun d hd ↦ ?_⟩
    rw [(mem_occupancySet_twoStateBaseMDP_iff d).mp hd.2]
  let νStar : StateActionSpace (Fin 2) Unit :=
    WithLp.toLp 2 (fun _ : Fin 2 × Unit ↦ (-1 : ℝ))
  have hν_ne : νStar ≠ 0 := by
    intro h0
    have hcoord := congrFun (congrArg WithLp.ofLp h0) (0, ())
    simp [νStar] at hcoord
  let wStar : StateActionSpace (Fin 2) Unit := twoStateUniformOcc + (1 : ℝ) • νStar
  have hw_ne : wStar ≠ 0 := by
    intro h0
    have hcoord := congrFun (congrArg WithLp.ofLp h0) (0, ())
    simp [wStar, twoStateUniformOcc, νStar] at hcoord
    norm_num at hcoord
  have hsub_f := mem_subdifferential_cmdpPrimalF_twoStateBaseMDP νStar
  have hsub_g : -νStar ∈ TauCeti.subdifferential (innerₗ (StateActionSpace (Fin 2) Unit))
      (cmdpPrimalG caseIIConstrainedMDP) twoStateUniformOcc := by
    refine mem_subdifferential_cmdpPrimalG_of_normal hdC fun z hz ↦ ?_
    have hz_sum : ∑ sa : Fin 2 × Unit, z.ofLp sa ≤ 1 := by
      simpa using hz 0
    have hd_sum : ∑ sa : Fin 2 × Unit, twoStateUniformOcc.ofLp sa = 1 := by
      simp [twoStateUniformOcc]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_neg, WithLp.ofLp_sub,
      Pi.neg_apply, Pi.sub_apply, νStar, neg_neg, mul_one]
    rw [Finset.sum_sub_distrib, hd_sum]
    linarith
  have hkkt : IsCmdpKKTPair caseIIConstrainedMDP twoStateUniformOcc twoStateUniformOcc νStar :=
    ⟨hsub_f, hsub_g, rfl⟩
  have hw_fix : wStar ∈ Function.fixedPoints (exactOsCmdpStep caseIIConstrainedMDP 1) :=
    mem_fixedPoints_exactOsCmdpStep_of_kkt caseIIConstrainedMDP zero_lt_one hkkt
  exact ⟨hqual, hpoly, hfeas, twoStateUniformOcc, νStar, wStar,
    twoStateUniformOcc_ne_zero, hν_ne, hw_ne, hw_fix, hkkt, hopt⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_14002

end

end
