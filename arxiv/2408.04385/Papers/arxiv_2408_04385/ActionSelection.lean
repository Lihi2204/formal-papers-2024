module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v1), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2408_04385.Propagation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

/-!
# Action Selection and Shrinking Action-Aspirations (Algorithm 2 & Lemma 2)

Directional action sets $\mathcal{A}_i$, shifting directions $y_i$, shrinking factors $r_i$ and
minimal shifting distances $\ell_i$ for candidate action-aspirations $\mathcal{E}_{a_i}$, feasible
mixture existence (**Lemma 2**), and $p_0$-optimal mixture existence,
formalizing Section 4.2 (lines 409–515, excluding Proposition 2) of Dima, Fischer, Heitzig, and
Oliver (`arXiv:2408.04385v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.directionalActionSet`, `directionalActionSet_nonempty`: directional
  action sets $\mathcal{A}_0 = \mathcal{A}$ and
  $\mathcal{A}_{j+1} = \{a \mid \mathcal{Q}^{\mathcal{R}}(s, a) \cap [x, V^{\pi_j}(s)] \neq
  \emptyset\}$.
- `Papers.arxiv_2408_04385.actionShiftTarget`, `actionShiftDir`, `actionShrinkFactor`,
  `actionShiftDist`, `shrinkActionAspiration`: procedure `ShrinkAspiration` of Algorithm 2.
- `Papers.arxiv_2408_04385.isGreatest_actionShrinkFactor`, `isLeast_actionShiftDist`,
  `shrinkActionAspiration_subset_refActionSimplex`: attainment and feasibility of
  $\mathcal{E}_{a_i}$.
- `Papers.arxiv_2408_04385.exists_candidate_mixture_pmf`: **Lemma 2** (`\label{lemmasolution}`,
  Equation 10), existence of a candidate mixture with $p_0 = 0$.
- `Papers.arxiv_2408_04385.exists_optimal_candidate_mixture_pmf`: attainment of the
  $p_0$-maximizing mixture linear program.

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`, Section 4.2, lines 409–515):
- Directional action sets (`\label{algC}` lines 11–14): `directionalActionSet`,
  `pureAction_mem_directionalActionSet`, `directionalActionSet_nonempty`.
- Shifting & shrinking procedure (`\label{algC}` lines 15–21, `\label{line:calcv}`–`calcy`):
  `actionShiftTarget`, `actionShiftDir`, `actionShrinkFactor`, `actionShiftDist`,
  `shrinkActionAspiration`, `isGreatest_actionShrinkFactor`, `isLeast_actionShiftDist`,
  `isCompactPolyhedron_shrinkActionAspiration`, `shrinkActionAspiration_subset_refActionSimplex`.
- Lemma 2 & LP optimality (`\label{lemmasolution}`, lines
  497–515): `exists_candidate_mixture_pmf`, `exists_optimal_candidate_mixture_pmf`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_04385

open Set
open scoped Pointwise

section ChoosingActions

variable {S A : Type*} {E : Environment S A} {d : ℕ} [Finite S]

private lemma mem_smul_sub_add_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set V} {r : ℝ} {e w y : V} :
    y ∈ r • (P - {e}) + {w} ↔ ∃ u ∈ P, r • (u - e) + w = y := by
  constructor
  · rintro ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨r • (u - e), ⟨u - e, ⟨u, hu, e, rfl, rfl⟩, rfl⟩, w, rfl, rfl⟩

private lemma mem_add_smul_sub_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set V} {r : ℝ} {e w y : V} :
    y ∈ {w} + r • (P - {e}) ↔ ∃ u ∈ P, w + r • (u - e) = y := by
  rw [add_comm, mem_smul_sub_add_iff]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [add_comm]

private def homothetyTranslate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : ℝ) (e w : V) : V →ᵃ[ℝ] V where
  toFun z := r • (z - e) + w
  linear := r • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_sub_assoc, smul_add]; abel

private lemma homothetyTranslate_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Set V) (r : ℝ) (e w : V) :
    homothetyTranslate r e w '' P = r • (P - {e}) + {w} := by
  ext y; rw [mem_smul_sub_add_iff]; rfl

/-- Directional action set $\mathcal{A}_i \subseteq \mathcal{A}$ at $(s, x)$: equals $\mathcal{A}$
for $i = 0$ and $\{a \mid \mathcal{Q}^{\mathcal{R}}(s, a) \cap [x, V^{\pi_j}(s)] \neq \emptyset\}$
for $i = j + 1$. -/
def directionalActionSet (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) : Set A :=
  Fin.cases Set.univ
    (fun j ↦ {a : A |
      (refActionSimplex R f s a ∩ segment ℝ x (markovStateVal (R j) f s.1)).Nonempty})
    i

theorem directionalActionSet_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) :
    directionalActionSet R f s x i = Fin.cases Set.univ
      (fun j ↦ {a : A |
        (refActionSimplex R f s a ∩ segment ℝ x (markovStateVal (R j) f s.1)).Nonempty}) i := by
  rfl

@[simp]
theorem directionalActionSet_zero (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) :
    directionalActionSet R f s x 0 = Set.univ := by
  rfl

@[simp]
theorem directionalActionSet_succ (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) :
    directionalActionSet R f s x j.succ =
      {a : A | (refActionSimplex R f s a ∩ segment ℝ x (markovStateVal (R j) f s.1)).Nonempty} := by
  rfl

/-- For any pure Markov reference tuple `R_pure`, `R_pure j s` belongs to
`directionalActionSet ... j.succ`. -/
theorem pureAction_mem_directionalActionSet [Finite A]
    (R_pure : Fin (d + 1) → PureMarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (j : Fin (d + 1)) :
    R_pure j s ∈ directionalActionSet (fun k ↦ (R_pure k).toMarkovPolicy) f s x j.succ := by
  let R := fun k ↦ (R_pure k).toMarkovPolicy
  refine ⟨markovStateVal (R j) f s.1, ?_, right_mem_segment ℝ x _⟩
  have hval : markovStateVal (R j) f s.1 = markovActionVal (R j) f s (R_pure j s) := by
    rw [← pureStateVal_def, pureStateVal_eq_pureActionVal, pureActionVal_def]
  exact hval ▸ markovActionVal_mem_refActionSimplex R f s (R_pure j s) j

/-- Every directional action set induced by a pure Markov reference tuple is nonempty. -/
theorem directionalActionSet_nonempty [Finite A] [Nonempty A]
    (R_pure : Fin (d + 1) → PureMarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) :
    (directionalActionSet (fun k ↦ (R_pure k).toMarkovPolicy) f s x i).Nonempty :=
  Fin.cases Set.univ_nonempty
    (fun j ↦ ⟨R_pure j s, pureAction_mem_directionalActionSet R_pure f s x j⟩) i

/-- Target point $v_i$ for action-aspiration shifting: centroid of $Q^{\pi_j}(s, a)$ at $i = 0$ and
$V^{\pi_j}(s)$ at $i = j + 1$. -/
noncomputable def actionShiftTarget (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (i : Fin (d + 2)) : EuclideanSpace ℝ (Fin d) :=
  Fin.cases
    ((Finset.univ : Finset (Fin (d + 1))).centroid ℝ fun j ↦ markovActionVal (R j) f s a)
    (fun j ↦ markovStateVal (R j) f s.1) i

theorem actionShiftTarget_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (i : Fin (d + 2)) :
    actionShiftTarget R f s a i = Fin.cases
      ((Finset.univ : Finset (Fin (d + 1))).centroid ℝ fun j ↦ markovActionVal (R j) f s a)
      (fun j ↦ markovStateVal (R j) f s.1) i := by
  rfl

@[simp]
theorem actionShiftTarget_zero (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    actionShiftTarget R f s a 0 =
      (Finset.univ : Finset (Fin (d + 1))).centroid ℝ fun j ↦ markovActionVal (R j) f s a := by
  rfl

@[simp]
theorem actionShiftTarget_succ (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (j : Fin (d + 1)) :
    actionShiftTarget R f s a j.succ = markovStateVal (R j) f s.1 := by
  rfl

/-- Under affine independence of $Q^{\pi_j}(s, a)$, `actionShiftTarget R f s a 0` equals
$C(\mathcal{Q}^{\mathcal{R}}(s, a))$. -/
theorem actionShiftTarget_zero_eq_polytopeVertexCenter {R : Fin (d + 1) → MarkovPolicy E}
    {f : EvalFn E d} {s : E.NonTerminal} {a : A}
    (hQ : AffineIndependent ℝ (fun j ↦ markovActionVal (R j) f s a)) :
    actionShiftTarget R f s a 0 = polytopeVertexCenter (refActionSimplex R f s a) := by
  rw [← refActionAffineSimplex_closedSimplex hQ, polytopeVertexCenter_closedSimplex,
    ← (refActionAffineSimplex hQ).univ_centroid_eq, actionShiftTarget_zero]
  congr 1; exact funext fun j ↦ (refActionAffineSimplex_points hQ j).symm

/-- Shifting direction $y_i = v_i - x$ for candidate index $i \in \mathrm{Fin}(d + 2)$. -/
noncomputable def actionShiftDir (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) :
    EuclideanSpace ℝ (Fin d) :=
  actionShiftTarget R f s a i - x

theorem actionShiftDir_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 2)) :
    actionShiftDir R f s a x i = actionShiftTarget R f s a i - x := by
  rfl

/-- Maximal action shrinking factor $r_i \in [0, r_{\max}]$ admitting $\ell \ge 0$ with
$\{\ell y_i + x\} + r(\mathcal{E}_s - \{x\}) \subseteq \mathcal{Q}^{\mathcal{R}}(s, a)$. -/
noncomputable def actionShrinkFactor (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : ℝ :=
  sSup {r ∈ Set.Icc 0 r_max | ∃ ℓ ≥ (0 : ℝ),
    {ℓ • actionShiftDir R f s a x i + x} + r • (E_s - {x}) ⊆ refActionSimplex R f s a}

theorem actionShrinkFactor_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) :
    actionShrinkFactor R f s r_max E_s x a i = sSup {r ∈ Set.Icc 0 r_max | ∃ ℓ ≥ (0 : ℝ),
      {ℓ • actionShiftDir R f s a x i + x} + r • (E_s - {x}) ⊆ refActionSimplex R f s a} := by
  rfl

/-- Minimal nonnegative shifting distance $\ell_i \ge 0$ realizing `actionShrinkFactor`. -/
noncomputable def actionShiftDist (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : ℝ :=
  sInf {ℓ : ℝ | 0 ≤ ℓ ∧ {ℓ • actionShiftDir R f s a x i + x} +
    actionShrinkFactor R f s r_max E_s x a i • (E_s - {x}) ⊆ refActionSimplex R f s a}

theorem actionShiftDist_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) :
    actionShiftDist R f s r_max E_s x a i = sInf {ℓ : ℝ | 0 ≤ ℓ ∧
      {ℓ • actionShiftDir R f s a x i + x} +
        actionShrinkFactor R f s r_max E_s x a i • (E_s - {x}) ⊆ refActionSimplex R f s a} := by
  rfl

/-- Shifted and shrunk candidate action aspiration
$\mathcal{E}_{a_i} = \{\ell_i y_i + x\} + r_i (\mathcal{E}_s - \{x\})$. -/
noncomputable def shrinkActionAspiration (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {actionShiftDist R f s r_max E_s x a i • actionShiftDir R f s a x i + x} +
    actionShrinkFactor R f s r_max E_s x a i • (E_s - {x})

theorem shrinkActionAspiration_def (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) (E_s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) :
    shrinkActionAspiration R f s r_max E_s x a i =
      {actionShiftDist R f s r_max E_s x a i • actionShiftDir R f s a x i + x} +
        actionShrinkFactor R f s r_max E_s x a i • (E_s - {x}) := by
  rfl

private lemma exists_zero_shrink_shift (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {E_s : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    {a : A} {i : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x i) :
    ∃ ℓ ≥ (0 : ℝ), {ℓ • actionShiftDir R f s a x i + x} + (0 : ℝ) • (E_s - {x}) ⊆
      refActionSimplex R f s a := by
  refine Fin.cases (fun _ ↦ ⟨1, zero_le_one, fun z hz ↦ ?_⟩) (fun j hj ↦ ?_) i ha
  · obtain ⟨_, _, rfl⟩ := mem_add_smul_sub_iff.mp hz
    simp only [actionShiftDir, actionShiftTarget_zero, one_smul, sub_add_cancel, zero_smul,
      add_zero, refActionSimplex_def]
    exact affineCombination_mem_convexHull
      (fun j _ ↦ by rw [Finset.centroidWeights_apply]; positivity)
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)
  · obtain ⟨w, hwQ, a₁, b₁, ha₁, hb₁, hab₁, hw_eq⟩ := hj
    refine ⟨b₁, hb₁, fun z hz ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := mem_add_smul_sub_iff.mp hz
    simp only [actionShiftDir, actionShiftTarget_succ, zero_smul, add_zero]
    have heq : b₁ • (markovStateVal (R j) f s.1 - x) + x = w := by
      rw [← hw_eq, show a₁ = 1 - b₁ by linarith, sub_smul, one_smul, smul_sub]; abel
    rwa [heq]

/-- Whenever $a \in \mathcal{A}_i$, $0 \le r_{\max}$, and $x \in \mathcal{E}_s$,
`actionShrinkFactor` attains the greatest element of the feasible shrinking set. -/
theorem isGreatest_actionShrinkFactor (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {r_max : ℝ} (hr_max : 0 ≤ r_max)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s)
    {a : A} {i : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x i) :
    IsGreatest {r ∈ Set.Icc 0 r_max | ∃ ℓ ≥ (0 : ℝ),
      {ℓ • actionShiftDir R f s a x i + x} + r • (E_s - {x}) ⊆ refActionSimplex R f s a}
      (actionShrinkFactor R f s r_max E_s x a i) := by
  set y := actionShiftDir R f s a x i
  set Q := refActionSimplex R f s a
  let Rset := {r ∈ Set.Icc 0 r_max | ∃ ℓ ≥ (0 : ℝ), {ℓ • y + x} + r • (E_s - {x}) ⊆ Q}
  have hRne : Rset.Nonempty := ⟨0, ⟨le_rfl, hr_max⟩, exists_zero_shrink_shift R f s ha⟩
  have hQclosed : IsClosed Q := (isCompact_refActionSimplex R f s a).isClosed
  have hsub_iff : ∀ r ℓ : ℝ, {ℓ • y + x} + r • (E_s - {x}) ⊆ Q ↔
      ∀ u ∈ E_s, (ℓ • y + x) + r • (u - x) ∈ Q := fun r ℓ ↦
    ⟨fun h u hu ↦ h (mem_add_smul_sub_iff.mpr ⟨u, hu, rfl⟩),
      fun h z hz ↦ let ⟨u, hu, heq⟩ := mem_add_smul_sub_iff.mp hz; heq ▸ h u hu⟩
  by_cases hy : y = 0
  · have hReq : Rset = Set.Icc 0 r_max ∩
        ⋂ u ∈ E_s, (fun r : ℝ ↦ x + r • (u - x)) ⁻¹' Q := by
      ext r; simp only [Rset, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      refine and_congr_right fun _ ↦ ⟨fun ⟨ℓ, _, h⟩ u hu ↦ ?_, fun h ↦ ⟨0, le_rfl, ?_⟩⟩
      · simpa [hy] using (hsub_iff r ℓ).mp h u hu
      · rw [hsub_iff]; simpa [hy] using h
    have hRcomp : IsCompact Rset := hReq ▸ isCompact_Icc.inter_right
      (isClosed_biInter fun u _ ↦ hQclosed.preimage (by fun_prop))
    exact hRcomp.isGreatest_sSup hRne
  · obtain ⟨B, hB⟩ := (isCompact_refActionSimplex R f s a).isBounded.exists_norm_le
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let Lmax : ℝ := (max B 0 + ‖x‖) / ‖y‖
    have hℓ_le : ∀ {r ℓ : ℝ}, 0 ≤ ℓ → (∀ u ∈ E_s, (ℓ • y + x) + r • (u - x) ∈ Q) → ℓ ≤ Lmax := by
      intro r ℓ hℓ0 hmem
      have hnormQ : ‖ℓ • y + x‖ ≤ B := hB _ (by simpa using hmem x hx)
      have htri : ‖ℓ • y‖ ≤ ‖ℓ • y + x‖ + ‖x‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (ℓ • y + x) x
      rw [norm_smul, Real.norm_of_nonneg hℓ0] at htri
      rw [le_div_iff₀ hy_pos]; linarith [le_max_left B 0]
    let F : Set (ℝ × ℝ) := (Set.Icc 0 r_max ×ˢ Set.Icc 0 Lmax) ∩
      ⋂ u ∈ E_s, (fun p : ℝ × ℝ ↦ (p.2 • y + x) + p.1 • (u - x)) ⁻¹' Q
    have hFcomp : IsCompact F := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_biInter fun u _ ↦ hQclosed.preimage (by fun_prop))
    have hReq : Rset = Prod.fst '' F := by
      ext r; simp only [Rset, F, mem_ofPred_eq, hsub_iff, mem_image, Prod.exists, mem_inter_iff,
        mem_prod, mem_Icc, mem_iInter, mem_preimage]
      exact ⟨fun ⟨hr, ℓ, hℓ0, hmem⟩ ↦ ⟨r, ℓ, ⟨⟨hr, hℓ0, hℓ_le hℓ0 hmem⟩, hmem⟩, rfl⟩,
        fun ⟨_, ℓ, ⟨⟨hr, hℓ0, _⟩, hmem⟩, rfl⟩ ↦ ⟨hr, ℓ, hℓ0, hmem⟩⟩
    exact (hReq ▸ hFcomp.image continuous_fst).isGreatest_sSup hRne

/-- Whenever $a \in \mathcal{A}_i$, $0 \le r_{\max}$, and $x \in \mathcal{E}_s$, `actionShiftDist`
attains the least nonnegative shifting distance for `actionShrinkFactor`. -/
theorem isLeast_actionShiftDist (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {r_max : ℝ} (hr_max : 0 ≤ r_max)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s)
    {a : A} {i : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x i) :
    IsLeast {ℓ : ℝ | 0 ≤ ℓ ∧ {ℓ • actionShiftDir R f s a x i + x} +
      actionShrinkFactor R f s r_max E_s x a i • (E_s - {x}) ⊆ refActionSimplex R f s a}
      (actionShiftDist R f s r_max E_s x a i) := by
  set y := actionShiftDir R f s a x i
  set r := actionShrinkFactor R f s r_max E_s x a i
  set Q := refActionSimplex R f s a
  let Lset := {ℓ : ℝ | 0 ≤ ℓ ∧ {ℓ • y + x} + r • (E_s - {x}) ⊆ Q}
  obtain ⟨ℓ₀, hℓ₀_nn, hℓ₀_sub⟩ := (isGreatest_actionShrinkFactor R f s hr_max hx ha).1.2
  let Lcap := Lset ∩ Set.Icc 0 ℓ₀
  have hLclosed : IsClosed Lset := by
    have hEq : Lset = Set.Ici 0 ∩ ⋂ u ∈ E_s, (fun ℓ : ℝ ↦ (ℓ • y + x) + r • (u - x)) ⁻¹' Q := by
      ext ℓ; simp only [Lset, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter, mem_preimage]
      exact and_congr_right fun _ ↦ ⟨fun h u hu ↦ h (mem_add_smul_sub_iff.mpr ⟨u, hu, rfl⟩),
        fun h z hz ↦ let ⟨u, hu, heq⟩ := mem_add_smul_sub_iff.mp hz; heq ▸ h u hu⟩
    exact hEq ▸ isClosed_Ici.inter (isClosed_biInter fun u _ ↦
      (isCompact_refActionSimplex R f s a).isClosed.preimage (by fun_prop))
  obtain ⟨⟨hmin_L, _, hmin_le₀⟩, hmin_lb⟩ :=
    (isCompact_Icc.inter_left hLclosed).isLeast_sInf ⟨ℓ₀, ⟨hℓ₀_nn, hℓ₀_sub⟩, hℓ₀_nn, le_rfl⟩
  have hLeast : IsLeast Lset (sInf Lcap) := ⟨hmin_L, fun ℓ hℓ ↦
    if hle : ℓ ≤ ℓ₀ then hmin_lb ⟨hℓ, hℓ.1, hle⟩ else hmin_le₀.trans (le_of_not_ge hle)⟩
  rwa [← hLeast.csInf_eq] at hLeast

theorem shrinkActionAspiration_nonempty (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) {E_s : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s) (a : A) (i : Fin (d + 2)) :
    (shrinkActionAspiration R f s r_max E_s x a i).Nonempty :=
  ⟨actionShiftDist R f s r_max E_s x a i • actionShiftDir R f s a x i + x,
    mem_add_smul_sub_iff.mpr ⟨x, hx, by simp⟩⟩

theorem convex_shrinkActionAspiration (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) {E_s : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ E_s)
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) :
    Convex ℝ (shrinkActionAspiration R f s r_max E_s x a i) :=
  (convex_singleton _).add ((hconv.sub (convex_singleton x)).smul _)

theorem isCompact_shrinkActionAspiration (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (r_max : ℝ) {E_s : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact E_s)
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) :
    IsCompact (shrinkActionAspiration R f s r_max E_s x a i) := by
  rw [shrinkActionAspiration_def, add_comm, ← homothetyTranslate_image]
  exact hcomp.image (by unfold homothetyTranslate; dsimp; fun_prop)

theorem isCompactPolyhedron_shrinkActionAspiration (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (r_max : ℝ)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsCompactPolyhedron E_s)
    (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin (d + 2)) :
    Convex.IsCompactPolyhedron (shrinkActionAspiration R f s r_max E_s x a i) := by
  rw [shrinkActionAspiration_def, add_comm]
  exact isCompactPolyhedron_smul_sub_add hP _ x _

theorem shrinkActionAspiration_subset_refActionSimplex (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {r_max : ℝ} (hr_max : 0 ≤ r_max)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s)
    {a : A} {i : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x i) :
    shrinkActionAspiration R f s r_max E_s x a i ⊆ refActionSimplex R f s a :=
  (isLeast_actionShiftDist R f s hr_max hx ha).1.2

private lemma shrinkActionAspiration_subset_shift_add (R : Fin (d + 1) → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) {r_max : ℝ} (hr0 : 0 ≤ r_max) (hr1 : r_max ≤ 1)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ E_s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s)
    {a : A} {i : Fin (d + 2)} (ha : a ∈ directionalActionSet R f s x i) :
    shrinkActionAspiration R f s r_max E_s x a i ⊆
      {actionShiftDist R f s r_max E_s x a i • actionShiftDir R f s a x i} + E_s := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := mem_add_smul_sub_iff.mp hy
  obtain ⟨hr_nn, hr_le⟩ := (isGreatest_actionShrinkFactor R f s hr0 hx ha).1.1
  have hr_le1 : actionShrinkFactor R f s r_max E_s x a i ≤ 1 := hr_le.trans hr1
  set r := actionShrinkFactor R f s r_max E_s x a i
  set z := actionShiftDist R f s r_max E_s x a i • actionShiftDir R f s a x i
  refine ⟨z, mem_singleton z, (1 - r) • x + r • u,
    hconv hx hu (sub_nonneg.mpr hr_le1) hr_nn (sub_add_cancel 1 r), ?_⟩
  simp only [sub_smul, one_smul, smul_sub]; abel

private lemma finset_sum_smul_subset_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (t : Finset ι) (w : ι → ℝ) {Y : ι → Set V} (hne : ∀ i ∈ t, (Y i).Nonempty) (S : Set V) :
    ∑ i ∈ t, w i • Y i ⊆ S ↔ ∀ g : ι → V, (∀ i ∈ t, g i ∈ Y i) → ∑ i ∈ t, w i • g i ∈ S := by
  classical
  refine ⟨fun hsub g hg ↦ hsub ?_, fun hall v hv ↦ ?_⟩
  · have hmem_sum : ∀ s : Finset ι, (∀ i ∈ s, g i ∈ Y i) →
        ∑ i ∈ s, w i • g i ∈ ∑ i ∈ s, w i • Y i := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hs
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact add_mem_add (smul_mem_smul_set (hs a (Finset.mem_insert_self a s)))
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    exact hmem_sum t hg
  · have hdec : ∀ (s : Finset ι) (v₀ : V), (∀ i ∈ s, (Y i).Nonempty) →
        v₀ ∈ ∑ i ∈ s, w i • Y i → ∃ g : ι → V, (∀ i ∈ s, g i ∈ Y i) ∧ ∑ i ∈ s, w i • g i = v₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact fun v₀ _ hv₀ ↦ ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim,
          by simpa using hv₀.symm⟩
      | insert a s has ih =>
        intro v₀ hne_s hv₀
        rw [Finset.sum_insert has] at hv₀
        obtain ⟨_, ⟨u, hu, rfl⟩, v', hv', rfl⟩ := hv₀
        obtain ⟨g, hg, rfl⟩ := ih v' (fun i hi ↦ hne_s i (Finset.mem_insert_of_mem hi)) hv'
        refine ⟨Function.update g a u, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | his
          · simpa using hu
          · simpa [show i ≠ a from fun h ↦ has (h ▸ his)] using hg i his
        · rw [Finset.sum_insert has, Function.update_self]
          exact congrArg _ (Finset.sum_congr rfl fun i his ↦ by
            simp [show i ≠ a from fun h ↦ has (h ▸ his)])
    obtain ⟨g, hg, rfl⟩ := hdec t v hne hv
    exact hall g hg

/-- Existence of a feasible candidate mixture distribution supported on directional indices
($p(0) = 0$) satisfying $\mathbb{E}_{i \sim p}[\mathcal{E}_{a_i}] =
\sum_{i=0}^{d+1} p_i \mathcal{E}_{a_i} \subseteq \mathcal{E}_s$. -/
theorem exists_candidate_mixture_pmf (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {r_max : ℝ} (hr0 : 0 ≤ r_max) (hr1 : r_max ≤ 1)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ E_s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s) (hsub : E_s ⊆ refStateSimplex R f s.1)
    (cand : (i : Fin (d + 2)) → {a : A // a ∈ directionalActionSet R f s x i}) :
    ∃ p : PMF (Fin (d + 2)), p 0 = 0 ∧
      pmfSetExpect p (fun i ↦ shrinkActionAspiration R f s r_max E_s x (cand i).1 i) ⊆ E_s ∧
      ∑ i : Fin (d + 2),
        (p i).toReal • shrinkActionAspiration R f s r_max E_s x (cand i).1 i ⊆ E_s := by
  classical
  let E_cand : Fin (d + 2) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ shrinkActionAspiration R f s r_max E_s x (cand i).1 i
  have hne_cand : ∀ i, (E_cand i).Nonempty := fun i ↦
    shrinkActionAspiration_nonempty R f s r_max hx (cand i).1 i
  let ℓ : Fin (d + 1) → ℝ := fun j ↦ actionShiftDist R f s r_max E_s x (cand j.succ).1 j.succ
  let y : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ markovStateVal (R j) f s.1 - x
  have hℓ_nn : ∀ j, 0 ≤ ℓ j := fun j ↦ (isLeast_actionShiftDist R f s hr0 hx (cand j.succ).2).1.1
  by_cases hzero : ∃ j₀ : Fin (d + 1), ℓ j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hp_sub : pmfSetExpect (PMF.pure j₀.succ) E_cand ⊆ E_s := by
      intro v hv; rw [mem_pmfSetExpect_iff] at hv
      obtain ⟨g, hg, rfl⟩ := hv; rw [pmfExpect_pure]
      have hmem := shrinkActionAspiration_subset_shift_add R f s hr0 hr1 hconv hx
        (cand j₀.succ).2 (hg j₀.succ (by simp))
      simpa [ℓ, hj₀] using hmem
    refine ⟨PMF.pure j₀.succ, ?_, hp_sub, pmfSetExpect_eq_sum_smul _ hne_cand ▸ hp_sub⟩
    simp [PMF.pure_apply, Ne.symm (Fin.succ_ne_zero j₀)]
  · push Not at hzero
    have hℓ_pos : ∀ j, 0 < ℓ j := fun j ↦ (hℓ_nn j).lt_of_ne' (hzero j)
    have hx_hull : x ∈ convexHull ℝ (Set.range fun j ↦ markovStateVal (R j) f s.1) :=
      refStateSimplex_def R f s.1 ▸ hsub hx
    rw [convexHull_range_eq_exists_affineCombination] at hx_hull
    obtain ⟨t, w₀, hw₀_nn, hw₀_sum, hw₀_comb⟩ := hx_hull
    let w : Fin (d + 1) → ℝ := fun j ↦ if j ∈ t then w₀ j else 0
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
      dsimp [w]; split_ifs with hj; exacts [hw₀_nn j hj, le_rfl]
    have hw_sum : ∑ j : Fin (d + 1), w j = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj ↦ by simp [w, hj]), ← hw₀_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [w, hj]
    have hw_x : ∑ j : Fin (d + 1), w j • markovStateVal (R j) f s.1 = x := by
      rw [← hw₀_comb, Finset.affineCombination_eq_linear_combination _ _ _ hw₀_sum,
        ← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj ↦ by simp [w, hj])]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [w, hj]
    have hwy_zero : ∑ j : Fin (d + 1), w j • y j = 0 := by
      simp only [y, smul_sub, Finset.sum_sub_distrib, hw_x, ← Finset.sum_smul, hw_sum,
        one_smul, sub_self]
    let u : Fin (d + 1) → ℝ := fun j ↦ w j / ℓ j
    have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ div_nonneg (hw_nn j) (hℓ_pos j).le
    have hSu_pos : 0 < ∑ j : Fin (d + 1), u j := by
      by_contra hnot
      have hSu0 := le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun j _ ↦ hu_nn j)
      have hw0 : ∀ j : Fin (d + 1), w j = 0 := fun j ↦
        (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hu_nn k).mp hSu0 j
          (Finset.mem_univ j))).resolve_right (hℓ_pos j).ne'
      simp [hw0] at hw_sum
    set Su := ∑ j : Fin (d + 1), u j
    let q : Fin (d + 1) → ℝ := fun j ↦ u j / Su
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg (hu_nn j) hSu_pos.le
    have hq_sum : ∑ j : Fin (d + 1), q j = 1 := by
      simp only [q, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hSu_pos.ne'
    let pmfFun : Fin (d + 2) → ENNReal := Fin.cases 0 (fun j ↦ ENNReal.ofReal (q j))
    let p : PMF (Fin (d + 2)) := PMF.ofFintype pmfFun (by
      rw [Fin.sum_univ_succ]; simp only [pmfFun, Fin.cases_zero, Fin.cases_succ, zero_add]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hq_nn j, hq_sum, ENNReal.ofReal_one])
    have hp0 : p 0 = 0 := by simp [p, pmfFun]
    have hpsucc_tr : ∀ j : Fin (d + 1), (p j.succ).toReal = q j := fun j ↦ by
      simp [p, pmfFun, ENNReal.toReal_ofReal (hq_nn j)]
    have hsub_pmf : pmfSetExpect p E_cand ⊆ E_s := by
      intro v hv; rw [mem_pmfSetExpect_iff] at hv; obtain ⟨g, hg, rfl⟩ := hv
      rw [pmfExpect_apply_fintype, Fin.sum_univ_succ]
      simp only [hp0, ENNReal.toReal_zero, zero_smul, zero_add, hpsucc_tr]
      have hmem_j : ∀ j : Fin (d + 1), ∃ e_j ∈ E_s,
          q j • g j.succ = q j • (ℓ j • y j) + q j • e_j := fun j ↦ by
        by_cases hqj : q j = 0
        · exact ⟨x, hx, by simp [hqj]⟩
        · have hpj_ne : p j.succ ≠ 0 := fun hp0' ↦ hqj (by rw [← hpsucc_tr j, hp0']; simp)
          obtain ⟨_, hz_eq, e_j, he_j, heq⟩ := shrinkActionAspiration_subset_shift_add R f s hr0
            hr1 hconv hx (cand j.succ).2 (hg j.succ hpj_ne)
          rw [mem_singleton_iff.mp hz_eq] at heq
          simp only [actionShiftDir, actionShiftTarget_succ] at heq
          exact ⟨e_j, he_j, by rw [← heq, smul_add]⟩
      choose e_sel he_mem he_eq using hmem_j
      simp_rw [he_eq, Finset.sum_add_distrib]
      have hz_sum : ∑ j : Fin (d + 1), q j • (ℓ j • y j) = 0 := by
        have hterm : ∀ j : Fin (d + 1), q j • (ℓ j • y j) = Su⁻¹ • (w j • y j) := fun j ↦ by
          dsimp [q, u]; rw [smul_smul, smul_smul, div_mul_eq_mul_div,
            div_mul_cancel₀ _ (hℓ_pos j).ne', div_eq_inv_mul]
        simp_rw [hterm, ← Finset.smul_sum, hwy_zero, smul_zero]
      rw [hz_sum, zero_add]
      exact hconv.sum_mem (fun j _ ↦ hq_nn j) hq_sum (fun j _ ↦ he_mem j)
    exact ⟨p, hp0, hsub_pmf, pmfSetExpect_eq_sum_smul p hne_cand ▸ hsub_pmf⟩

/-- Existence of a $p_0$-optimal candidate mixture distribution
$p^* \in \Delta(\mathrm{Fin}(d + 2))$ maximizing $p_0$ subject to
$\mathbb{E}_{i \sim p}[\mathcal{E}_{a_i}] \subseteq \mathcal{E}_s$. -/
theorem exists_optimal_candidate_mixture_pmf (R : Fin (d + 1) → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) {r_max : ℝ} (hr0 : 0 ≤ r_max) (hr1 : r_max ≤ 1)
    {E_s : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ E_s) (hcomp : IsCompact E_s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E_s) (hsub : E_s ⊆ refStateSimplex R f s.1)
    (cand : (i : Fin (d + 2)) → {a : A // a ∈ directionalActionSet R f s x i}) :
    ∃ p_opt : PMF (Fin (d + 2)),
      pmfSetExpect p_opt
        (fun i ↦ shrinkActionAspiration R f s r_max E_s x (cand i).1 i) ⊆ E_s ∧
      ∀ p : PMF (Fin (d + 2)),
        pmfSetExpect p (fun i ↦ shrinkActionAspiration R f s r_max E_s x (cand i).1 i) ⊆ E_s →
          (p 0).toReal ≤ (p_opt 0).toReal := by
  let E_cand : Fin (d + 2) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ shrinkActionAspiration R f s r_max E_s x (cand i).1 i
  have hne_cand : ∀ i : Fin (d + 2), (E_cand i).Nonempty := fun i ↦
    shrinkActionAspiration_nonempty R f s r_max hx (cand i).1 i
  let Feas : Set (Fin (d + 2) → ℝ) :=
    {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • E_cand i ⊆ E_s}
  have hFeas_eq : Feas = Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
      ({w | ∑ i, w i = 1} ∩
        ⋂ (g : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (_ : ∀ i, g i ∈ E_cand i),
          (fun w : Fin (d + 2) → ℝ ↦ ∑ i, w i • g i) ⁻¹' E_s) := by
    ext w; simp only [Feas, mem_ofPred_eq, finset_sum_smul_subset_iff Finset.univ w
      (fun i _ ↦ hne_cand i) E_s, Finset.mem_univ, forall_true_left, mem_inter_iff,
      mem_univ_pi, mem_Icc, mem_iInter, mem_preimage]
    exact ⟨fun ⟨hnn, hsum, hall⟩ ↦ ⟨fun i ↦ ⟨hnn i, hsum ▸ Finset.single_le_sum
        (fun j _ ↦ hnn j) (Finset.mem_univ i)⟩, hsum, hall⟩,
      fun ⟨hIcc, hsum, hall⟩ ↦ ⟨fun i ↦ (hIcc i).1, hsum, hall⟩⟩
  have hFeas_comp : IsCompact Feas := by
    rw [hFeas_eq]
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ hcomp.isClosed.preimage
        (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const))
  obtain ⟨p₀, -, -, hp₀_sum⟩ := exists_candidate_mixture_pmf R f s hr0 hr1 hconv hx hsub cand
  have hp_sum1 : ∀ q : PMF (Fin (d + 2)), ∑ i : Fin (d + 2), (q i).toReal = 1 := fun q ↦ by
    have h1 : ∑ i : Fin (d + 2), q i = 1 := by simpa [tsum_fintype] using q.tsum_coe
    have htr := (ENNReal.toReal_sum (s := Finset.univ) fun i _ ↦ q.apply_ne_top i).symm
    rwa [h1, ENNReal.toReal_one] at htr
  obtain ⟨w_opt, ⟨hw_nn, hw_sum, hw_sub⟩, hw_max⟩ := hFeas_comp.exists_isMaxOn
    ⟨fun i ↦ (p₀ i).toReal, fun _ ↦ ENNReal.toReal_nonneg, hp_sum1 p₀, hp₀_sum⟩
    (continuous_apply 0).continuousOn
  let p_opt : PMF (Fin (d + 2)) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w_opt i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one])
  have hp_opt_tr : ∀ i, (p_opt i).toReal = w_opt i := fun i ↦ by
    simp [p_opt, ENNReal.toReal_ofReal (hw_nn i)]
  refine ⟨p_opt, ?_, fun p hp ↦ ?_⟩
  · rw [pmfSetExpect_eq_sum_smul p_opt hne_cand]; simpa [hp_opt_tr] using hw_sub
  · rw [hp_opt_tr 0]
    exact hw_max ⟨fun _ ↦ ENNReal.toReal_nonneg, hp_sum1 p,
      pmfSetExpect_eq_sum_smul p hne_cand ▸ hp⟩

end ChoosingActions

end Papers.arxiv_2408_04385
