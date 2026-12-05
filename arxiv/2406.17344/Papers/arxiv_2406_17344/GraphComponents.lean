module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17344.RealTransitionMatrix

import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Connected Components, Essential Components, and Recurrence/Transience Criteria

This module formalizes the path correspondence between ordered-field weighted graphs `b` and their
real transition matrices `realTransMat b U`, strongly connected and essential components, and the
first component-based recurrence and transience criteria:

1. **Path correspondence, reachability, weight monotonicity, and path reversal**:
   `isDirectedPath_realTransMat_iff_isGraphPath`, `reaches_realTransMat_iff_exists_graphPath`,
   `asympLe_vertexWeight_of_reaches_realTransMat`, `reaches_realTransMat_symm_iff_asympEq`,
   `communicates_realTransMat_iff_exists_graphPath`, and `isDirectedPath_reverse_of_communicates`.
2. **Strongly connected and essential components, criteria, and counterexamples**:
   `IsGraphMutuallyReachable`, `IsStronglyConnectedComponent`, `IsInternalEssentialComponent`,
   `IsEssentialComponent`, `isStronglyConnectedComponent_iff_isIrreducibleClass`,
   `isEssentialComponent_iff_isEssentialClass`, `exists_isEssentialComponent_of_isRecurrentVertex`,
   `IsEssentialComponent.isRecurrentVertex_of_finite`,
   `isTransientVertex_of_not_mem_isEssentialComponent`, and `Hyperreal` counterexamples
   `exists_nonarchimedean_path_asympEq_not_communicates` and
   `exists_nonarchimedean_internalEssential_not_essentialClass_and_transient`.

## Main declarations

- `isDirectedPath_realTransMat_iff_isGraphPath`, `reaches_realTransMat_iff_exists_graphPath`,
  `asympLe_vertexWeight_of_adjStep_realTransMat`, `asympLe_vertexWeight_of_reaches_realTransMat`,
  `reaches_realTransMat_symm_iff_asympEq`, `communicates_realTransMat_iff_exists_graphPath`,
  `isDirectedPath_reverse_of_communicates`
- `IsGraphMutuallyReachable`, `IsStronglyConnectedComponent`, `IsInternalEssentialComponent`,
  `IsEssentialComponent`, `isStronglyConnectedComponent_iff_isIrreducibleClass`,
  `isEssentialComponent_iff_isEssentialClass`,
  `isInternalEssentialComponent_univ_iff_isEssentialClass`
- `exists_isEssentialComponent_of_isRecurrentVertex`,
  `IsEssentialComponent.isRecurrentVertex_of_finite`,
  `isTransientVertex_of_not_mem_isEssentialComponent`,
  `isTransientVertex_of_not_mem_isInternalEssentialComponent`,
  `exists_nonarchimedean_path_asympEq_not_communicates`,
  `exists_nonarchimedean_internalEssential_not_essentialClass_and_transient`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 3.2, lines 589–707):
  - `\label{thm::bxby}` (Theorem 3.9, lines 589–650) & `\label{cor310}` (Corollary 3.10,
    lines 653–661): `isDirectedPath_realTransMat_iff_isGraphPath`,
    `reaches_realTransMat_iff_exists_graphPath`, `asympLe_vertexWeight_of_reaches_realTransMat`,
    `reaches_realTransMat_symm_iff_asympEq`, `communicates_realTransMat_iff_exists_graphPath`,
    `isDirectedPath_reverse_of_communicates`.
  - `\label{def::StronglyCCGr}` (Definition 3.11, lines 666–672) & `\label{Corollary:classesb(x)}`
    (Corollary 3.12, lines 674–676): `IsGraphMutuallyReachable`, `IsStronglyConnectedComponent`,
    `isStronglyConnectedComponent_iff_maximal_of_nonempty`,
    `isStronglyConnectedComponent_iff_isIrreducibleClass`.
  - Definition 3.13 (lines 680–687), `\label{Corollary:essentialclasses}` (Corollary 3.14,
    lines 691–696), & `\label{thm:rectranscomponent}` (Theorem 3.15, lines 699–707):
    `IsInternalEssentialComponent`, `IsEssentialComponent`,
    `isEssentialComponent_iff_isEssentialClass`, `exists_isEssentialComponent_of_isRecurrentVertex`,
    `IsEssentialComponent.isRecurrentVertex_of_finite`,
    `isTransientVertex_of_not_mem_isEssentialComponent`.

## Formalization Notes

- **Erratum 4 — Theorem 3.9(c) (`\label{thm::bxby}`, lines 608–610) & Definition 3.11 /
  Corollary 3.12 (`\label{def::StronglyCCGr}`, lines 666–676)
  require `b(x_i, x_{i+1}) ≃ b(x_i)` at intermediate vertices**: Requiring only `b(x) ≃ b(y)` and
  `b(x_i, x_{i+1}) ≃ b(x)` lets `b(x_i) ≫ b(x)`, giving `realTransMat b U x_i x_{i+1} = 0`. On
  `V = Fin 4` over `Hyperreal` (`b(0,1) = b(1,2) = 1`, `b(1,3) = Hyperreal.epsilon⁻¹`, `U = univ`),
  `b(0) = b(2) = 1` along `![0, 1, 2]`, yet `0` does not reach `2` and `{0, 2}` is maximal under the
  unguarded path relation without being an irreducible class
  (`exists_nonarchimedean_path_asympEq_not_communicates`). Including
  `AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc))` repairs both statements.
- **Erratum 5 — Definition 3.13 (lines 680–687), Corollary 3.14
  (`\label{Corollary:essentialclasses}`, lines 691–693), and Theorem 3.15(a)
  (`\label{thm:rectranscomponent}`, line 701) when `U ≠ univ`**: `IsInternalEssentialComponent`
  omits boundary escape to `V \ U` (and line 692 writes "strongly connected components" for
  "essential components"). On `V = Fin 3` over `Hyperreal` (`0 - 1 - 2` of unit weight,
  `U = C = {0, 1}`), `C` is finite and internally essential, yet `1` steps to `2 ∉ U` with
  probability `1 / 2`, so `C` is not an essential class and every `x ∈ C` is transient
  (`exists_nonarchimedean_internalEssential_not_essentialClass_and_transient`). Adding
  `∀ x ∈ C, ∀ y ∉ U, AsympLt (b x y) (vertexWeight b x)` defines `IsEssentialComponent`.
-/

public section

namespace Papers.arxiv_2406_17344

section PathCorrespondence

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem eq_of_notMem_of_reaches_realTransMat {b : V → V → K} {U : Set V} {x y : V}
    (hx : x ∉ U) (h : Reaches (realTransMat b U) x y) : x = y := by
  rw [reaches_iff] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a c hab _ ih =>
    have hac : a = c := by
      by_contra hne; exact (adjStep_iff.mp hab) (realTransMat_of_notMem_of_ne b hx hne)
    subst hac; exact ih hx

/-- Any state reaching a vertex `y ∈ U` under `realTransMat b U` must itself belong to `U`. -/
theorem mem_of_reaches_realTransMat {b : V → V → K} {U : Set V} {x y : V}
    (hy : y ∈ U) (h : Reaches (realTransMat b U) x y) : x ∈ U := by
  by_contra hx; exact hx (eq_of_notMem_of_reaches_realTransMat hx h ▸ hy)

/-- A finite sequence `γ : Fin (n + 1) → V` ending in `U` is a directed path for `realTransMat b U`
if and only if `γ` is an undirected `b`-path inside `U` satisfying
`AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc))` at every step. -/
theorem isDirectedPath_realTransMat_iff_isGraphPath {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {n : ℕ} {γ : Fin (n + 1) → V}
    (hlast : γ (Fin.last n) ∈ U) :
    IsDirectedPath (realTransMat b U) γ ↔ IsGraphPath b U γ ∧
      ∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) := by
  constructor
  · intro hdir
    have hback : ∀ m : ℕ, (hm : m ≤ n) → γ ⟨n - m, by omega⟩ ∈ U := fun m ↦ by
      induction m with
      | zero => intro _; simpa [Fin.last] using hlast
      | succ m ih =>
        intro hm
        let i : Fin n := ⟨n - (m + 1), by omega⟩
        have hsucc : γ i.succ ∈ U := by
          have heq : i.succ = ⟨n - m, by omega⟩ := by ext; simp [i]; omega
          rw [heq]; exact ih (by omega)
        rcases (adjStep_realTransMat_iff hb hlf).mp (isDirectedPath_iff.mp hdir i) with
          ⟨hnot, heq⟩ | ⟨hmem, _⟩
        · exact (hnot (heq ▸ hsucc)).elim
        · exact hmem
    have hmem : ∀ k : Fin (n + 1), γ k ∈ U := fun k ↦ by
      have heq : (⟨n - (n - k.1), by omega⟩ : Fin (n + 1)) = k := by ext; simp; omega
      simpa [heq] using hback (n - k.1) (by omega)
    have hstep : ∀ i : Fin n, GraphAdj b (γ i.castSucc) (γ i.succ) ∧
        AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) := fun i ↦ by
      rcases (adjStep_realTransMat_iff hb hlf).mp (isDirectedPath_iff.mp hdir i) with
        ⟨hnot, _⟩ | ⟨_, hp⟩
      · exact (hnot (hmem i.castSucc)).elim
      · have hadj : GraphAdj b (γ i.castSucc) (γ i.succ) := (normWeight_pos_iff hb hlf).mp
          ((normWeight_nonneg hb _ _).lt_of_ne' (hp.eq_zero_iff.not.mpr one_ne_zero))
        have hbw := (graphAdj_iff.mp hadj).trans_le (le_vertexWeight hb hlf _ _)
        rw [normWeight_def] at hp; exact ⟨hadj, (asympEq_div_one_iff hbw.ne').mp hp⟩
    exact ⟨isGraphPath_iff.mpr ⟨hmem, fun i ↦ (hstep i).1⟩, fun i ↦ (hstep i).2⟩
  · rintro ⟨hpath, hedge⟩
    refine isDirectedPath_iff.mpr fun i ↦ (adjStep_realTransMat_iff hb hlf).mpr
      (.inr ⟨hpath.mem i.castSucc, ?_⟩)
    have hbw := (graphAdj_iff.mp (hpath.adj i)).trans_le (le_vertexWeight hb hlf _ _)
    rw [normWeight_def, asympEq_div_one_iff hbw.ne']; exact hedge i

/-- For `y ∈ U`, `Reaches (realTransMat b U) x y` holds if and only if there exists a `b`-path `γ`
in `U` from `x` to `y` with `AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc))`
for all `i : Fin n`. -/
theorem reaches_realTransMat_iff_exists_graphPath {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (hy : y ∈ U) :
    Reaches (realTransMat b U) x y ↔ ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ ∧
        ∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) := by
  rw [reaches_iff_exists_directedPath]
  exact exists_congr fun n ↦ exists_congr fun γ ↦ and_congr_right fun _ ↦
    and_congr_right fun hlast ↦ isDirectedPath_realTransMat_iff_isGraphPath hb hlf (hlast ▸ hy)

/-- If `AsympEq (b x y) (vertexWeight b x)`, then `AsympLe (vertexWeight b x) (vertexWeight b y)`.
-/
theorem asympLe_vertexWeight_of_asympEq_edge {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {x y : V} (h : AsympEq (b x y) (vertexWeight b x)) :
    AsympLe (vertexWeight b x) (vertexWeight b y) := by
  refine (asympEq_iff.mp h).2.trans (asympLe_iff.mpr ⟨1, one_pos, ?_⟩)
  rw [Rat.cast_one, one_mul, abs_of_nonneg (hb.nonneg x y),
    abs_of_nonneg (vertexWeight_nonneg hb y), hb.symm x y]
  exact le_vertexWeight hb hlf y x

/-- Every one-step transition `AdjStep (realTransMat b U) x y` satisfies
`AsympLe (vertexWeight b x) (vertexWeight b y)`. -/
theorem asympLe_vertexWeight_of_adjStep_realTransMat {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (h : AdjStep (realTransMat b U) x y) :
    AsympLe (vertexWeight b x) (vertexWeight b y) := by
  rcases (adjStep_realTransMat_iff hb hlf).mp h with ⟨_, rfl⟩ | ⟨_, hp⟩
  · exact AsympLe.refl _
  · have hadj : GraphAdj b x y := (normWeight_pos_iff hb hlf).mp
      ((normWeight_nonneg hb x y).lt_of_ne' (hp.eq_zero_iff.not.mpr one_ne_zero))
    have hbw := (graphAdj_iff.mp hadj).trans_le (le_vertexWeight hb hlf x y)
    rw [normWeight_def] at hp
    exact asympLe_vertexWeight_of_asympEq_edge hb hlf ((asympEq_div_one_iff hbw.ne').mp hp)

/-- Endpoint vertex-weight monotonicity along `Reaches (realTransMat b U) x y`. -/
theorem asympLe_vertexWeight_of_reaches_realTransMat {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (h : Reaches (realTransMat b U) x y) :
    AsympLe (vertexWeight b x) (vertexWeight b y) := by
  rw [reaches_iff] at h
  induction h with
  | refl => exact AsympLe.refl _
  | tail _ hstep ih => exact ih.trans (asympLe_vertexWeight_of_adjStep_realTransMat hb hlf hstep)

/-- Given `x, y ∈ U` with `Reaches (realTransMat b U) x y`, return reachability
`Reaches (realTransMat b U) y x` holds iff `AsympEq (vertexWeight b x) (vertexWeight b y)`. -/
theorem reaches_realTransMat_symm_iff_asympEq {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : Reaches (realTransMat b U) x y) :
    Reaches (realTransMat b U) y x ↔ AsympEq (vertexWeight b x) (vertexWeight b y) := by
  refine ⟨fun hyx ↦ asympEq_iff.mpr ⟨asympLe_vertexWeight_of_reaches_realTransMat hb hlf hxy,
    asympLe_vertexWeight_of_reaches_realTransMat hb hlf hyx⟩, fun hbxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · exact Reaches.refl x
  · obtain ⟨n, hp_xy⟩ := (reaches_realTransMat_iff_exists_asympEq hb hlf hx hy).mp hxy
    have hp_ne : restrictNormWeightPow b U n ⟨x, hx⟩ ⟨y, hy⟩ ≠ 0 :=
      hp_xy.eq_zero_iff.not.mpr one_ne_zero
    rcases n with _ | m
    · exact (hp_ne (restrictNormWeightPow_zero_of_ne b U fun h ↦ hne (congrArg Subtype.val h))).elim
    · rw [restrictNormWeightPow_succ] at hp_ne
      obtain ⟨z, hz⟩ : ∃ z : U, normWeight b x z * restrictNormWeightPow b U m z ⟨y, hy⟩ ≠ 0 := by
        by_contra hall; push Not at hall; exact hp_ne (finsum_eq_zero_of_forall_eq_zero hall)
      have hadj := (normWeight_pos_iff hb hlf).mp
        ((normWeight_nonneg hb x z).lt_of_ne' (left_ne_zero_of_mul hz))
      have hby_ne : vertexWeight b y ≠ 0 := hbxy.eq_zero_iff.not.mp
        ((graphAdj_iff.mp hadj).trans_le (le_vertexWeight hb hlf x z)).ne'
      have hrev := vertexWeight_mul_restrictNormWeightPow_comm hb hlf U (m + 1) ⟨x, hx⟩ ⟨y, hy⟩
      have heq_yx : restrictNormWeightPow b U (m + 1) ⟨y, hy⟩ ⟨x, hx⟩ =
          (vertexWeight b x / vertexWeight b y) *
            restrictNormWeightPow b U (m + 1) ⟨x, hx⟩ ⟨y, hy⟩ := by
        apply mul_left_cancel₀ hby_ne; rw [← hrev]; field_simp [hby_ne]
      refine (reaches_realTransMat_iff_exists_asympEq hb hlf hy hx).mpr ⟨m + 1, ?_⟩
      rw [heq_yx]; simpa using ((asympEq_div_one_iff hby_ne).mpr hbxy).mul hp_xy

/-- Communicating states under `realTransMat b U` have asymptotically equivalent vertex weights. -/
theorem asympEq_vertexWeight_of_communicates_realTransMat {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (h : Communicates (realTransMat b U) x y) :
    AsympEq (vertexWeight b x) (vertexWeight b y) :=
  asympEq_iff.mpr
    ⟨asympLe_vertexWeight_of_reaches_realTransMat hb hlf (communicates_iff.mp h).1,
     asympLe_vertexWeight_of_reaches_realTransMat hb hlf (communicates_iff.mp h).2⟩

private theorem asympEq_along_directedPath_of_communicates {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U : Set V} {n : ℕ}
    {γ : Fin (n + 1) → V} (hdir : IsDirectedPath (realTransMat b U) γ)
    (hcomm : Communicates (realTransMat b U) (γ 0) (γ (Fin.last n))) :
    ∀ k : Fin (n + 1), AsympEq (vertexWeight b (γ k)) (vertexWeight b (γ 0)) := by
  have hb0n := asympEq_vertexWeight_of_communicates_realTransMat hb hlf hcomm
  have hprefix : ∀ k : Fin (n + 1), Reaches (realTransMat b U) (γ 0) (γ k) := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact Reaches.refl _
    | succ i ih => exact ih.trans (AdjStep.reaches (isDirectedPath_iff.mp hdir i))
  have hsub : ∀ m : ℕ, (hm : m ≤ n) →
      Reaches (realTransMat b U) (γ ⟨n - m, by omega⟩) (γ (Fin.last n)) := fun m ↦ by
    induction m with
    | zero => intro _; simp [Fin.last]
    | succ m ih =>
      intro hm
      let i : Fin n := ⟨n - (m + 1), by omega⟩
      have heq : i.succ = ⟨n - m, by omega⟩ := by ext; simp [i]; omega
      exact (AdjStep.reaches (heq ▸ isDirectedPath_iff.mp hdir i)).trans (ih (by omega))
  intro k
  have heq : (⟨n - (n - k.1), by omega⟩ : Fin (n + 1)) = k := by ext; simp; omega
  have hsuffix : Reaches (realTransMat b U) (γ k) (γ (Fin.last n)) := by
    simpa [heq] using hsub (n - k.1) (by omega)
  exact asympEq_iff.mpr
    ⟨(asympLe_vertexWeight_of_reaches_realTransMat hb hlf hsuffix).trans (asympEq_iff.mp hb0n).2,
     asympLe_vertexWeight_of_reaches_realTransMat hb hlf (hprefix k)⟩

/-- Mutual reachability characterization inside `U`: `Communicates (realTransMat b U) x y` holds iff
`AsympEq (vertexWeight b x) (vertexWeight b y)` and there exists a `b`-path `γ` in `U` from `x` to
`y` with `b(γ_i, γ_{i+1}) ≃ b(γ_i)` and `b(γ_i, γ_{i+1}) ≃ b(x)` at every step. -/
theorem communicates_realTransMat_iff_exists_graphPath {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    Communicates (realTransMat b U) x y ↔ AsympEq (vertexWeight b x) (vertexWeight b y) ∧
      ∃ (n : ℕ) (γ : Fin (n + 1) → V), γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ ∧
        ∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) ∧
          AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b x) := by
  constructor
  · intro hcomm
    have hbxy := asympEq_vertexWeight_of_communicates_realTransMat hb hlf hcomm
    obtain ⟨n, γ, h0, hlast, hpath, hedge⟩ :=
      (reaches_realTransMat_iff_exists_graphPath hb hlf hy).mp (communicates_iff.mp hcomm).1
    have hdir :=
      (isDirectedPath_realTransMat_iff_isGraphPath hb hlf (hlast ▸ hy)).mpr ⟨hpath, hedge⟩
    have hcomm' : Communicates (realTransMat b U) (γ 0) (γ (Fin.last n)) := by rwa [h0, hlast]
    have hvert := asympEq_along_directedPath_of_communicates hb hlf hdir hcomm'
    exact ⟨hbxy, n, γ, h0, hlast, hpath,
      fun i ↦ ⟨hedge i, (hedge i).trans (h0 ▸ hvert i.castSucc)⟩⟩
  · rintro ⟨hbxy, n, γ, h0, hlast, hpath, hedge⟩
    have hxy := (reaches_realTransMat_iff_exists_graphPath hb hlf hy).mpr
      ⟨n, γ, h0, hlast, hpath, fun i ↦ (hedge i).1⟩
    exact communicates_iff.mpr
      ⟨hxy, (reaches_realTransMat_symm_iff_asympEq hb hlf hx hy hxy).mpr hbxy⟩

/-- Reversal of directed paths between communicating vertices in `U`. -/
theorem isDirectedPath_reverse_of_communicates {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} (hU : x ∈ U ∨ y ∈ U)
    (hcomm : Communicates (realTransMat b U) x y) {n : ℕ} {γ : Fin (n + 1) → V}
    (h0 : γ 0 = x) (hlast : γ (Fin.last n) = y) (hdir : IsDirectedPath (realTransMat b U) γ) :
    IsDirectedPath (realTransMat b U) (fun i ↦ γ i.rev) ∧ IsGraphPath b U (fun i ↦ γ i.rev) := by
  have hxU : x ∈ U := hU.elim id fun hyU ↦
    mem_of_reaches_realTransMat hyU (communicates_iff.mp hcomm).1
  have hyU : y ∈ U := hU.elim (fun hxU' ↦
    mem_of_reaches_realTransMat hxU' (communicates_iff.mp hcomm).2) id
  obtain ⟨hpath, hedge⟩ :=
    (isDirectedPath_realTransMat_iff_isGraphPath hb hlf (hlast ▸ hyU)).mp hdir
  have hcomm' : Communicates (realTransMat b U) (γ 0) (γ (Fin.last n)) := by rwa [h0, hlast]
  have hvert := asympEq_along_directedPath_of_communicates hb hlf hdir hcomm'
  have hrev_last : (fun i : Fin (n + 1) ↦ γ i.rev) (Fin.last n) ∈ U := by
    simpa [Fin.rev_last, h0] using hxU
  refine ⟨(isDirectedPath_realTransMat_iff_isGraphPath hb hlf hrev_last).mpr
    ⟨hpath.reverse hb, fun i ↦ ?_⟩, hpath.reverse hb⟩
  let j : Fin n := i.rev
  have hc : i.castSucc.rev = j.succ := by ext; simp [j, Fin.rev]; omega
  have hs : i.succ.rev = j.castSucc := by ext; simp [j, Fin.rev]
  rw [hc, hs, hb.symm (γ j.succ) (γ j.castSucc)]
  exact ((hedge j).trans (hvert j.castSucc)).trans (hvert j.succ).symm

end PathCorrespondence

section ComponentDefs

variable {V K : Type*} [Field K] [LinearOrder K]

/-- Mutual graph-path reachability inside `U`: `C ⊆ U` and every pair `x, y ∈ C` is joined by a
`b`-path `γ` in `U` with `b(x) ≃ b(γ_i, γ_{i+1}) ≃ b(γ_i)` and `b(γ_i, γ_{i+1}) ≃ b(y)`. -/
def IsGraphMutuallyReachable (b : V → V → K) (U C : Set V) : Prop :=
  C ⊆ U ∧ ∀ x ∈ C, ∀ y ∈ C, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
    γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ ∧ ∀ i : Fin n,
      AsympEq (vertexWeight b x) (b (γ i.castSucc) (γ i.succ)) ∧
      AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) ∧
      AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b y)
theorem isGraphMutuallyReachable_def (b : V → V → K) (U C : Set V) :
    IsGraphMutuallyReachable b U C = (C ⊆ U ∧ ∀ x ∈ C, ∀ y ∈ C, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ ∧ ∀ i : Fin n,
        AsympEq (vertexWeight b x) (b (γ i.castSucc) (γ i.succ)) ∧
        AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) ∧
        AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b y)) := by rfl
theorem isGraphMutuallyReachable_iff {b : V → V → K} {U C : Set V} :
    IsGraphMutuallyReachable b U C ↔ C ⊆ U ∧ ∀ x ∈ C, ∀ y ∈ C, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ ∧ ∀ i : Fin n,
        AsympEq (vertexWeight b x) (b (γ i.castSucc) (γ i.succ)) ∧
        AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc)) ∧
        AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b y) := .rfl
theorem IsGraphMutuallyReachable.subset {b : V → V → K} {U C : Set V}
    (h : IsGraphMutuallyReachable b U C) : C ⊆ U := h.1

/-- A *strongly connected component* of `b` with respect to `U` is a nonempty inclusion-maximal
subset `C ⊆ U` satisfying `IsGraphMutuallyReachable b U C`. -/
def IsStronglyConnectedComponent (b : V → V → K) (U C : Set V) : Prop :=
  C.Nonempty ∧ Maximal (IsGraphMutuallyReachable b U) C
theorem isStronglyConnectedComponent_def (b : V → V → K) (U C : Set V) :
    IsStronglyConnectedComponent b U C = (C.Nonempty ∧ Maximal (IsGraphMutuallyReachable b U) C) :=
  by rfl
theorem isStronglyConnectedComponent_iff {b : V → V → K} {U C : Set V} :
    IsStronglyConnectedComponent b U C ↔ C.Nonempty ∧ Maximal (IsGraphMutuallyReachable b U) C :=
  .rfl
theorem IsStronglyConnectedComponent.nonempty {b : V → V → K} {U C : Set V}
    (h : IsStronglyConnectedComponent b U C) : C.Nonempty := h.1
theorem IsStronglyConnectedComponent.subset {b : V → V → K} {U C : Set V}
    (h : IsStronglyConnectedComponent b U C) : C ⊆ U := h.2.prop.1

/-- When `U` is nonempty, `IsStronglyConnectedComponent b U C` coincides with
`Maximal (IsGraphMutuallyReachable b U) C` since `{u₀}` strictly dominates `∅`. -/
theorem isStronglyConnectedComponent_iff_maximal_of_nonempty {b : V → V → K} {U C : Set V}
    (hU : U.Nonempty) :
    IsStronglyConnectedComponent b U C ↔ Maximal (IsGraphMutuallyReachable b U) C := by
  refine ⟨And.right, fun hmax ↦ ⟨?_, hmax⟩⟩
  obtain ⟨u₀, hu₀⟩ := hU
  have hsing : IsGraphMutuallyReachable b U {u₀} := ⟨Set.singleton_subset_iff.mpr hu₀,
    fun _ hx _ hy ↦ ⟨0, fun _ ↦ u₀, (Set.mem_singleton_iff.mp hx).symm,
      (Set.mem_singleton_iff.mp hy).symm, isGraphPath_zero.mpr hu₀, fun i ↦ i.elim0⟩⟩
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
  exact hmax.le_of_ge hsing (Set.empty_subset _) (Set.mem_singleton u₀)

/-- Internal essential component condition inside `U`: `C` is a strongly connected component of `b`
with respect to `U` such that every `b`-path `γ` in `U` starting in `C` with
`b(γ_i, γ_{i+1}) ≃ b(γ_i)` at every step satisfies `b(γ_0) ≃ b(γ_n)`. -/
def IsInternalEssentialComponent (b : V → V → K) (U C : Set V) : Prop :=
  IsStronglyConnectedComponent b U C ∧ ∀ x ∈ C, ∀ y ∈ U, ∀ (n : ℕ) (γ : Fin (n + 1) → V),
    γ 0 = x → γ (Fin.last n) = y → IsGraphPath b U γ →
      (∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc))) →
      AsympEq (vertexWeight b x) (vertexWeight b y)
theorem isInternalEssentialComponent_def (b : V → V → K) (U C : Set V) :
    IsInternalEssentialComponent b U C = (IsStronglyConnectedComponent b U C ∧
      ∀ x ∈ C, ∀ y ∈ U, ∀ (n : ℕ) (γ : Fin (n + 1) → V),
        γ 0 = x → γ (Fin.last n) = y → IsGraphPath b U γ →
          (∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc))) →
          AsympEq (vertexWeight b x) (vertexWeight b y)) := by rfl
theorem isInternalEssentialComponent_iff {b : V → V → K} {U C : Set V} :
    IsInternalEssentialComponent b U C ↔ IsStronglyConnectedComponent b U C ∧
      ∀ x ∈ C, ∀ y ∈ U, ∀ (n : ℕ) (γ : Fin (n + 1) → V),
        γ 0 = x → γ (Fin.last n) = y → IsGraphPath b U γ →
          (∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b (γ i.castSucc))) →
          AsympEq (vertexWeight b x) (vertexWeight b y) := .rfl
theorem IsInternalEssentialComponent.isStronglyConnectedComponent {b : V → V → K} {U C : Set V}
    (h : IsInternalEssentialComponent b U C) : IsStronglyConnectedComponent b U C := h.1
theorem IsInternalEssentialComponent.subset {b : V → V → K} {U C : Set V}
    (h : IsInternalEssentialComponent b U C) : C ⊆ U := h.1.subset

/-- An *essential component* of `b` with respect to `U` is an internal essential component with
negligible boundary escape weights `AsympLt (b x y) (vertexWeight b x)` for `x ∈ C`, `y ∉ U`. -/
def IsEssentialComponent (b : V → V → K) (U C : Set V) : Prop :=
  IsInternalEssentialComponent b U C ∧ ∀ x ∈ C, ∀ y ∉ U, AsympLt (b x y) (vertexWeight b x)
theorem isEssentialComponent_def (b : V → V → K) (U C : Set V) : IsEssentialComponent b U C =
    (IsInternalEssentialComponent b U C ∧ ∀ x ∈ C, ∀ y ∉ U, AsympLt (b x y) (vertexWeight b x)) :=
  by rfl
theorem isEssentialComponent_iff {b : V → V → K} {U C : Set V} : IsEssentialComponent b U C ↔
    IsInternalEssentialComponent b U C ∧ ∀ x ∈ C, ∀ y ∉ U, AsympLt (b x y) (vertexWeight b x) :=
  .rfl
theorem IsEssentialComponent.isInternalEssentialComponent {b : V → V → K} {U C : Set V}
    (h : IsEssentialComponent b U C) : IsInternalEssentialComponent b U C := h.1
theorem IsEssentialComponent.isStronglyConnectedComponent {b : V → V → K} {U C : Set V}
    (h : IsEssentialComponent b U C) : IsStronglyConnectedComponent b U C :=
  h.1.isStronglyConnectedComponent
theorem IsEssentialComponent.subset {b : V → V → K} {U C : Set V}
    (h : IsEssentialComponent b U C) : C ⊆ U := h.1.subset

/-- On `U = Set.univ`, `IsEssentialComponent` coincides with `IsInternalEssentialComponent`. -/
@[simp] theorem isEssentialComponent_univ_iff {b : V → V → K} {C : Set V} :
    IsEssentialComponent b Set.univ C ↔ IsInternalEssentialComponent b Set.univ C := by
  simp [IsEssentialComponent]

end ComponentDefs

section ComponentTheorems

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `IsGraphMutuallyReachable b U C` is equivalent to `C ⊆ U` and pairwise mutual reachability
`Communicates (realTransMat b U)` on `C`. -/
theorem isGraphMutuallyReachable_iff_communicates {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U C : Set V} : IsGraphMutuallyReachable b U C ↔
      C ⊆ U ∧ ∀ x ∈ C, ∀ y ∈ C, Communicates (realTransMat b U) x y :=
  ⟨fun ⟨hCU, hpath⟩ ↦ ⟨hCU, fun x hxC y hyC ↦ by
    obtain ⟨n, γ, h0, hlast, hp, hedge⟩ := hpath x hxC y hyC
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (h0.symm.trans hlast) ▸ Communicates.refl x
    · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      exact (communicates_realTransMat_iff_exists_graphPath hb hlf (hCU hxC) (hCU hyC)).mpr
        ⟨(hedge i₀).1.trans (hedge i₀).2.2, n, γ, h0, hlast, hp,
         fun i ↦ ⟨(hedge i).2.1, (hedge i).1.symm⟩⟩⟩,
   fun ⟨hCU, hcomm⟩ ↦ ⟨hCU, fun x hxC y hyC ↦ by
    obtain ⟨hbxy, n, γ, h0, hlast, hp, hedge⟩ :=
      (communicates_realTransMat_iff_exists_graphPath hb hlf (hCU hxC) (hCU hyC)).mp
        (hcomm x hxC y hyC)
    exact ⟨n, γ, h0, hlast, hp, fun i ↦ ⟨(hedge i).2.symm, (hedge i).1, (hedge i).2.trans hbxy⟩⟩⟩⟩

/-- Every irreducible class of `realTransMat b U` is either contained in `U` or a singleton `{x}`
with `x ∉ U`. -/
theorem irreducibleClass_realTransMat_subset_or_eq_singleton (b : V → V → K) {U C : Set V}
    (hC : IsIrreducibleClass (realTransMat b U) C) : C ⊆ U ∨ ∃ x ∉ U, C = {x} := by
  obtain ⟨x₀, rfl⟩ := isIrreducibleClass_iff.mp hC
  by_cases hx₀ : x₀ ∈ U
  · exact .inl fun y hy ↦
      mem_of_reaches_realTransMat hx₀ (communicates_iff.mp (mem_irreducibleClass_iff.mp hy)).2
  · refine .inr ⟨x₀, hx₀, Set.ext fun y ↦ ?_⟩
    rw [mem_irreducibleClass_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (eq_of_notMem_of_reaches_realTransMat hx₀ (communicates_iff.mp h).1).symm,
      by rintro rfl; exact Communicates.refl y⟩

private theorem subset_iff_not_exists_absorbing_singleton [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U C : Set V} (hC : IsIrreducibleClass (realTransMat b U) C) :
    C ⊆ U ↔ ¬ ∃ x, IsAbsorbingState (realTransMat b U) x ∧ C = {x} := by
  simp_rw [isAbsorbingState_realTransMat_iff hg U]
  rcases irreducibleClass_realTransMat_subset_or_eq_singleton b hC with hCU | ⟨x, hxU, rfl⟩
  · exact ⟨fun _ ⟨x, hxU, hCx⟩ ↦ hxU (hCU (hCx ▸ Set.mem_singleton x)), fun _ ↦ hCU⟩
  · exact ⟨fun hCU ↦ (hxU (hCU (Set.mem_singleton x))).elim, fun hnot ↦ (hnot ⟨x, hxU, rfl⟩).elim⟩

/-- Strongly connected components of `b` with respect to `U` are precisely the irreducible classes
of `realTransMat b U` contained in `U`. -/
theorem isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U C : Set V} :
    IsStronglyConnectedComponent b U C ↔ IsIrreducibleClass (realTransMat b U) C ∧ C ⊆ U := by
  constructor
  · rintro ⟨⟨x, hxC⟩, hmax⟩
    obtain ⟨hCU, hcomm⟩ := (isGraphMutuallyReachable_iff_communicates hb hlf).mp hmax.prop
    let D := irreducibleClass (realTransMat b U) x
    have hDU : D ⊆ U := fun y hy ↦
      mem_of_reaches_realTransMat (hCU hxC) (communicates_iff.mp (mem_irreducibleClass_iff.mp hy)).2
    have hD_mut : IsGraphMutuallyReachable b U D :=
      (isGraphMutuallyReachable_iff_communicates hb hlf).mpr ⟨hDU, fun _ ha _ hb' ↦
        (isIrreducibleClass_irreducibleClass (realTransMat b U) x).communicates ha hb'⟩
    have hCD : C ⊆ D := fun y hyC ↦ mem_irreducibleClass_iff.mpr (hcomm x hxC y hyC)
    exact ⟨Set.Subset.antisymm hCD (hmax.le_of_ge hD_mut hCD) ▸
      isIrreducibleClass_irreducibleClass _ x, hCU⟩
  · rintro ⟨hC, hCU⟩
    obtain ⟨x, hxC⟩ := hC.nonempty
    refine ⟨⟨x, hxC⟩, (isGraphMutuallyReachable_iff_communicates hb hlf).mpr
      ⟨hCU, fun _ ha _ hb' ↦ hC.communicates ha hb'⟩, fun D hD hCD y hyD ↦ ?_⟩
    rw [hC.eq_irreducibleClass hxC]
    exact mem_irreducibleClass_iff.mpr
      (((isGraphMutuallyReachable_iff_communicates hb hlf).mp hD).2 x (hCD hxC) y hyD)

/-- Strongly connected components of `b` with respect to `U` are precisely the irreducible classes
of `realTransMat b U` that are not absorbing singletons. -/
theorem isStronglyConnectedComponent_iff_isIrreducibleClass [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U C : Set V} :
    IsStronglyConnectedComponent b U C ↔ IsIrreducibleClass (realTransMat b U) C ∧
      ¬ ∃ x, IsAbsorbingState (realTransMat b U) x ∧ C = {x} := by
  rw [isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset
    hg.isWeighted hg.isLocallyFinite]
  exact and_congr_right (subset_iff_not_exists_absorbing_singleton hg)

/-- Essential components of `b` with respect to `U` are precisely the essential classes of
`realTransMat b U` contained in `U`. -/
theorem isEssentialComponent_iff_isEssentialClass_and_subset [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U C : Set V} :
    IsEssentialComponent b U C ↔ IsEssentialClass (realTransMat b U) C ∧ C ⊆ U := by
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  constructor
  · rintro ⟨⟨hscc, hint⟩, hbdry⟩
    obtain ⟨hC, hCU⟩ :=
      (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset hb hlf).mp hscc
    refine ⟨isEssentialClass_iff_isClosedStateSet.mpr
      ⟨hC, isClosedStateSet_iff_forall_adjStep.mpr fun x hxC y hadj ↦ ?_⟩, hCU⟩
    have hyU : y ∈ U := by
      by_contra hyU; exact (adjStep_iff.mp hadj)
        (realTransMat_eq_zero_of_asympLt (fun h ↦ hyU (h ▸ hCU hxC)) (hbdry x hxC y hyU))
    obtain ⟨n, γ, h0, hlast, hpath, hedge⟩ :=
      (reaches_realTransMat_iff_exists_graphPath hb hlf hyU).mp hadj.reaches
    have hyx := (reaches_realTransMat_symm_iff_asympEq hb hlf (hCU hxC) hyU hadj.reaches).mpr
      (hint x hxC y hyU n γ h0 hlast hpath hedge)
    rw [hC.eq_irreducibleClass hxC]
    exact mem_irreducibleClass_iff.mpr (communicates_iff.mpr ⟨hadj.reaches, hyx⟩)
  · rintro ⟨hess, hCU⟩
    refine ⟨⟨(isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset hb hlf).mpr
      ⟨hess.isIrreducibleClass, hCU⟩, fun x hxC y hyU n γ h0 hlast hpath hedge ↦ ?_⟩,
      fun x hxC y hyU ↦ ?_⟩
    · have hxy := (reaches_realTransMat_iff_exists_graphPath hb hlf hyU).mpr
        ⟨n, γ, h0, hlast, hpath, hedge⟩
      exact asympEq_vertexWeight_of_communicates_realTransMat hb hlf
        (hess.isIrreducibleClass.communicates hxC (hess.isClosedStateSet.mem_of_reaches hxC hxy))
    · have hnot_eq : ¬ AsympEq (normWeight b x y) 1 := fun hp ↦
        hyU (hCU (hess.isClosedStateSet.mem_of_adjStep hxC
          ((adjStep_realTransMat_iff hb hlf).mpr (.inr ⟨hCU hxC, hp⟩))))
      have hle1 : AsympLe (normWeight b x y) 1 := asympLe_one_iff.mpr
        (isAtMostFinite_iff_mem_archimedean.mpr (normWeight_mem_archimedean hb hlf x y))
      have hlt1 : AsympLt (normWeight b x y) 1 :=
        asympLt_iff_not_asympLe.mpr fun h1 ↦ hnot_eq (asympEq_iff.mpr ⟨hle1, h1⟩)
      refine asympLt_iff.mpr fun q hq ↦ ?_
      have hq' := asympLt_iff.mp hlt1 q hq
      rwa [normWeight_def, abs_div, abs_one, mul_one,
        div_lt_iff₀ (abs_pos.mpr (vertexWeight_pos hg x).ne')] at hq'

/-- Essential components of `b` with respect to `U` are precisely the essential classes of
`realTransMat b U` that are not absorbing singletons. -/
theorem isEssentialComponent_iff_isEssentialClass [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U C : Set V} :
    IsEssentialComponent b U C ↔ IsEssentialClass (realTransMat b U) C ∧
      ¬ ∃ x, IsAbsorbingState (realTransMat b U) x ∧ C = {x} := by
  rw [isEssentialComponent_iff_isEssentialClass_and_subset hg]
  exact and_congr_right fun hess ↦
    subset_iff_not_exists_absorbing_singleton hg hess.isIrreducibleClass

/-- On `U = Set.univ`, internal essential components coincide with essential classes of
`realTransMat b Set.univ`. -/
theorem isInternalEssentialComponent_univ_iff_isEssentialClass [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} :
    IsInternalEssentialComponent b Set.univ C ↔ IsEssentialClass (realTransMat b Set.univ) C := by
  rw [← isEssentialComponent_univ_iff, isEssentialComponent_iff_isEssentialClass_and_subset hg]
  simp

/-- Every recurrent vertex `x ∈ U` belongs to an essential component of `b` with respect to `U`. -/
theorem exists_isEssentialComponent_of_isRecurrentVertex [Countable V] [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {U : Set V} {x : V}
    (hx : x ∈ U) (hrec : IsRecurrentVertex b U x) : ∃ C, IsEssentialComponent b U C ∧ x ∈ C := by
  have hπ := isTransitionMatrix_realTransMat hg U
  let C := irreducibleClass (realTransMat b U) x
  have hrecC : IsRecurrentClass (realTransMat b U) C := hπ.isRecurrentClass_iff_exists.mpr
    ⟨isIrreducibleClass_irreducibleClass _ x, x, mem_irreducibleClass_self x,
      isRecurrentVertex_iff.mp hrec⟩
  have hCU : C ⊆ U := fun y hy ↦
    mem_of_reaches_realTransMat hx (communicates_iff.mp (mem_irreducibleClass_iff.mp hy)).2
  exact ⟨C, (isEssentialComponent_iff_isEssentialClass_and_subset hg).mpr
    ⟨hrecC.isEssentialClass hπ, hCU⟩, mem_irreducibleClass_self x⟩

/-- Every recurrent vertex `x ∈ U` belongs to an internal essential component with respect to `U`.
-/
theorem exists_isInternalEssentialComponent_of_isRecurrentVertex [Countable V] [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {U : Set V} {x : V}
    (hx : x ∈ U) (hrec : IsRecurrentVertex b U x) :
    ∃ C, IsInternalEssentialComponent b U C ∧ x ∈ C :=
  let ⟨C, hC, hxC⟩ := exists_isEssentialComponent_of_isRecurrentVertex hg hx hrec
  ⟨C, hC.isInternalEssentialComponent, hxC⟩

/-- Every vertex belonging to a finite essential component is recurrent. -/
theorem IsEssentialComponent.isRecurrentVertex_of_finite [Countable V] [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {U C : Set V}
    (hC : IsEssentialComponent b U C) (hfin : C.Finite) {x : V} (hx : x ∈ C) :
    IsRecurrentVertex b U x :=
  isRecurrentVertex_iff.mpr (((((isEssentialComponent_iff_isEssentialClass_and_subset hg).mp hC).1
    ).isRecurrentClass_of_finite (isTransitionMatrix_realTransMat hg U) hfin).isRecurrentState hx)

/-- Any vertex `x ∈ U` not contained in any essential component is transient. -/
theorem isTransientVertex_of_not_mem_isEssentialComponent [Countable V] [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {U : Set V} {x : V} (hx : x ∈ U)
    (hnot : ∀ C, IsEssentialComponent b U C → x ∉ C) : IsTransientVertex b U x :=
  isTransientVertex_iff_not_isRecurrentVertex.mpr fun hrec ↦
    let ⟨C, hC, hxC⟩ := exists_isEssentialComponent_of_isRecurrentVertex hg hx hrec; hnot C hC hxC

/-- Any vertex `x ∈ U` not contained in any internal essential component is transient. -/
theorem isTransientVertex_of_not_mem_isInternalEssentialComponent [Countable V] [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {U : Set V} {x : V} (hx : x ∈ U)
    (hnot : ∀ C, IsInternalEssentialComponent b U C → x ∉ C) : IsTransientVertex b U x :=
  isTransientVertex_of_not_mem_isEssentialComponent hg hx
    fun C hC ↦ hnot C hC.isInternalEssentialComponent

end ComponentTheorems

section Counterexamples

private theorem isConnectedGraph_of_hub {V K : Type*} [Field K] [LinearOrder K]
    {b : V → V → K} (hb : IsWeightedGraph b) (v₀ : V) (hhub : ∀ x : V, x = v₀ ∨ GraphAdj b x v₀) :
    IsConnectedGraph b := isConnectedGraph_iff.mpr fun x y ↦ by
  have hpath : ∀ z : V, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = z ∧ γ (Fin.last n) = v₀ ∧ IsGraphPath b Set.univ γ := fun z ↦
    (hhub z).elim (fun h ↦ ⟨0, fun _ ↦ v₀, h.symm, rfl, isGraphPath_zero.mpr trivial⟩) fun hadj ↦
      ⟨1, ![z, v₀], rfl, rfl,
        isGraphPath_iff.mpr ⟨fun _ ↦ trivial, fun i ↦ by fin_cases i; exact hadj⟩⟩
  obtain ⟨m, γ₁, h₁0, h₁m, hp₁⟩ := hpath x
  obtain ⟨n, γ₂, h₂0, h₂n, hp₂⟩ := hpath y
  refine ⟨m + n, appendPath γ₁ (fun i ↦ γ₂ i.rev), by simp [h₁0], ?_,
    hp₁.append (hp₂.reverse hb) (by simp [h₁m, Fin.rev_zero, h₂n])⟩
  rw [appendPath_last _ _ (by simp [h₁m, Fin.rev_zero, h₂n])]; simp [Fin.rev_last, h₂0]

/-- Non-Archimedean counterexample on `V = Fin 4` over `Hyperreal` (`U = Set.univ`): `0` and `2`
satisfy `vertexWeight b 0 = vertexWeight b 2 = 1` along `![0, 1, 2]` with `b 0 1 = b 1 2 = 1`, yet
`b 1 3 = Hyperreal.epsilon⁻¹` prevents `0` from reaching `2`, and `{0, 2}` is maximal for the
unguarded path relation without being an irreducible class. -/
theorem exists_nonarchimedean_path_asympEq_not_communicates :
    ∃ b : Fin 4 → Fin 4 → Hyperreal, ¬ Archimedean Hyperreal ∧ IsOrderedFieldGraph b ∧
      AsympEq (vertexWeight b 0) (vertexWeight b 2) ∧
      (∃ (n : ℕ) (γ : Fin (n + 1) → Fin 4), γ 0 = 0 ∧ γ (Fin.last n) = 2 ∧
        IsGraphPath b Set.univ γ ∧
        ∀ i : Fin n, AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b 0)) ∧
      ¬ Reaches (realTransMat b Set.univ) 0 2 ∧
      Maximal (fun D : Set (Fin 4) ↦ D ⊆ Set.univ ∧ ∀ u ∈ D, ∀ v ∈ D,
        ∃ (n : ℕ) (γ : Fin (n + 1) → Fin 4), γ 0 = u ∧ γ (Fin.last n) = v ∧
          IsGraphPath b Set.univ γ ∧ ∀ i : Fin n,
            AsympEq (vertexWeight b u) (b (γ i.castSucc) (γ i.succ)) ∧
            AsympEq (b (γ i.castSucc) (γ i.succ)) (vertexWeight b v)) ({0, 2} : Set (Fin 4)) ∧
      ¬ IsIrreducibleClass (realTransMat b Set.univ) ({0, 2} : Set (Fin 4)) := by
  let ω : Hyperreal := Hyperreal.epsilon⁻¹
  have hε_pos : (0 : Hyperreal) < Hyperreal.epsilon := Hyperreal.epsilon_pos
  have hω_pos : 0 < ω := inv_pos.mpr hε_pos
  have hε_inf : IsInfinitesimal Hyperreal.epsilon := isInfinitesimal_iff.mpr
    (ValuationSubring.standardPartHom_eq_zero_iff.mp
      ValuationSubring.standardPartHom_hyperreal_epsilon)
  let b : Fin 4 → Fin 4 → Hyperreal := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then ω else 0
  have hb : IsWeightedGraph b := isWeightedGraph_iff.mpr
    ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [b, hω_pos.le],
     fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [b], fun x ↦ by fin_cases x <;> simp [b]⟩
  have hlf : IsLocallyFiniteGraph b := isLocallyFiniteGraph_iff.mpr fun _ ↦ Set.toFinite _
  have hconn : IsConnectedGraph b := isConnectedGraph_of_hub hb 1 fun x ↦ by
    fin_cases x <;> simp [graphAdj_iff, b, hω_pos]
  have hg : IsOrderedFieldGraph b := isOrderedFieldGraph_iff.mpr ⟨hb, hconn, hlf⟩
  have hbw0 : vertexWeight b 0 = 1 := by simp [vertexWeight_def, finsum_eq_sum_of_fintype, b]
  have hbw1 : vertexWeight b 1 = 2 + ω := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_four]; simp [b]; ring
  have hbw2 : vertexWeight b 2 = 1 := by simp [vertexWeight_def, finsum_eq_sum_of_fintype, b]
  have hbw3 : vertexWeight b 3 = ω := by simp [vertexWeight_def, finsum_eq_sum_of_fintype, b]
  have h1_lt_ω : AsympLt (1 : Hyperreal) ω := (asympLt_iff_div one_pos hω_pos).mpr fun c hc ↦ by
    have hc' := isInfinitesimal_iff_forall_rat_pos.mp hε_inf c hc
    rw [abs_of_pos hε_pos] at hc'; simpa [ω] using hc'
  have h1_lt_bw1 : AsympLt (1 : Hyperreal) (vertexWeight b 1) :=
    h1_lt_ω.trans_asympLe (asympLe_iff.mpr ⟨1, one_pos, by
      rw [hbw1, Rat.cast_one, one_mul, abs_of_pos hω_pos, abs_of_pos (by linarith)]; linarith⟩)
  have hpath02 : IsGraphPath b Set.univ ![0, 1, 2] :=
    isGraphPath_iff.mpr ⟨fun _ ↦ trivial, fun i ↦ by fin_cases i <;> simp [graphAdj_iff, b]⟩
  have hπ12 : realTransMat b Set.univ 1 2 = 0 :=
    realTransMat_eq_zero_of_asympLt (by decide) (by simpa [b] using h1_lt_bw1)
  have hclosed013 : IsClosedStateSet (realTransMat b Set.univ) ({0, 1, 3} : Set (Fin 4)) := by
    refine isClosedStateSet_iff_forall_adjStep.mpr fun u hu v huv ↦ ?_
    have hzero : ∀ w : Fin 4, b w 2 = 0 → realTransMat b Set.univ w 2 = 0 := fun w hw ↦ by
      rw [realTransMat_of_mem hb hlf trivial 2, show (⟨normWeight b w 2, _⟩ :
        ValuationSubring.archimedean Hyperreal) = 0 from Subtype.ext (by simp [normWeight_def, hw]),
        realPart_zero]
    by_contra hv; have hv2 : v = 2 := by fin_cases v <;> simp_all
    subst hv2; rcases hu with rfl | rfl | rfl
    · exact (adjStep_iff.mp huv) (hzero 0 (by simp [b]))
    · exact (adjStep_iff.mp huv) hπ12
    · exact (adjStep_iff.mp huv) (hzero 3 (by simp [b]))
  have hnot_reach02 : ¬ Reaches (realTransMat b Set.univ) 0 2 := fun hr ↦ by
    have hmem := hclosed013.mem_of_reaches (by simp) hr; simp at hmem
  refine ⟨b, Hyperreal.not_archimedean, hg, by rw [hbw0, hbw2]; exact AsympEq.refl 1,
    ⟨2, ![0, 1, 2], rfl, rfl, hpath02, fun i ↦ by rw [hbw0]; fin_cases i <;> simp [b]⟩,
    hnot_reach02, ⟨⟨Set.subset_univ _, fun u hu v hv ↦ by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨0, ![0], rfl, rfl, isGraphPath_zero.mpr trivial, fun i ↦ i.elim0⟩
      · exact ⟨2, ![0, 1, 2], rfl, rfl, hpath02,
          fun i ↦ by rw [hbw0, hbw2]; fin_cases i <;> simp [b]⟩
      · exact ⟨2, fun k ↦ ![0, 1, 2] k.rev, rfl, rfl, hpath02.reverse hb,
          fun i ↦ by rw [hbw0, hbw2]; fin_cases i <;> simp [b]⟩
      · exact ⟨0, ![2], rfl, rfl, isGraphPath_zero.mpr trivial, fun i ↦ i.elim0⟩⟩,
      fun D hD hsub z hzD ↦ by
        obtain ⟨n, γ, h0, hlast, _, hedge⟩ := hD.2 0 (hsub (by simp)) z hzD
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [hlast.symm.trans h0]
        · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
          have h0z : AsympEq 1 (vertexWeight b z) := hbw0 ▸ (hedge i₀).1.trans (hedge i₀).2
          fin_cases z
          · simp
          · dsimp at h0z; exact (not_asympLe_of_asympLt h1_lt_bw1 (asympEq_iff.mp h0z).2).elim
          · simp
          · dsimp at h0z; rw [hbw3] at h0z
            exact (not_asympLe_of_asympLt h1_lt_ω (asympEq_iff.mp h0z).2).elim⟩,
    fun hC ↦ hnot_reach02 (communicates_iff.mp (hC.communicates (by simp) (by simp))).1⟩

/-- Non-Archimedean boundary-escape counterexample on `V = Fin 3` over `Hyperreal`: on the
unit-weight path `0 - 1 - 2` with `U = C = {0, 1}`, `C` is a finite internal essential component
(`IsInternalEssentialComponent b U C`), yet `C` is not an essential class of `realTransMat b U` and
every vertex in `C` is transient. -/
theorem exists_nonarchimedean_internalEssential_not_essentialClass_and_transient :
    let b : Fin 3 → Fin 3 → Hyperreal := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let U : Set (Fin 3) := ({0, 1} : Set (Fin 3))
    let C : Set (Fin 3) := ({0, 1} : Set (Fin 3))
    ¬ Archimedean Hyperreal ∧ IsOrderedFieldGraph b ∧ C.Finite ∧
      IsInternalEssentialComponent b U C ∧ ¬ IsEssentialClass (realTransMat b U) C ∧
      ∀ x ∈ C, IsTransientVertex b U x := by
  intro b U C
  have hb : IsWeightedGraph b := isWeightedGraph_iff.mpr
    ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [b],
     fun x y ↦ by fin_cases x <;> fin_cases y <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  have hlf : IsLocallyFiniteGraph b := isLocallyFiniteGraph_iff.mpr fun _ ↦ Set.toFinite _
  have hconn : IsConnectedGraph b := isConnectedGraph_of_hub hb 1 fun x ↦ by
    fin_cases x <;> simp [graphAdj_iff, b]
  have hg : IsOrderedFieldGraph b := isOrderedFieldGraph_iff.mpr ⟨hb, hconn, hlf⟩
  have hbw0 : vertexWeight b 0 = 1 := by simp [vertexWeight_def, finsum_eq_sum_of_fintype, b]
  have hbw1 : vertexWeight b 1 = 2 := by
    rw [vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_three]; dsimp [b]; norm_num
  have hadj01 : AdjStep (realTransMat b U) 0 1 := (adjStep_realTransMat_iff hb hlf).mpr
    (.inr ⟨by simp [U], by rw [normWeight_def, hbw0]; simp [b]⟩)
  have h12_eq : AsympEq ((1 : Hyperreal) / 2) 1 := (asympEq_div_one_iff two_ne_zero).mpr
    (asympEq_iff.mpr ⟨asympLe_iff.mpr ⟨1, one_pos, by norm_num⟩,
      asympLe_iff.mpr ⟨2, two_pos, by norm_num⟩⟩)
  have hadj10 : AdjStep (realTransMat b U) 1 0 := (adjStep_realTransMat_iff hb hlf).mpr
    (.inr ⟨by simp [U], by simpa [normWeight_def, hbw1, b] using h12_eq⟩)
  have hadj12 : AdjStep (realTransMat b U) 1 2 := (adjStep_realTransMat_iff hb hlf).mpr
    (.inr ⟨by simp [U], by simpa [normWeight_def, hbw1, b] using h12_eq⟩)
  have h2_notU : (2 : Fin 3) ∉ U := by simp [U]
  have hC_eq : C = irreducibleClass (realTransMat b U) 0 := by
    ext y; fin_cases y
    · simp [C]
    · simp [C, mem_irreducibleClass_iff, communicates_iff, hadj01.reaches, hadj10.reaches]
    · simp only [Fin.reduceFinMk, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self,
        C, mem_irreducibleClass_iff, communicates_iff, false_iff, not_and]
      exact fun _ h20 ↦ h2_notU (mem_of_reaches_realTransMat (by simp [U]) h20)
  have hC_irr : IsIrreducibleClass (realTransMat b U) C :=
    hC_eq ▸ isIrreducibleClass_irreducibleClass _ 0
  have hscc : IsStronglyConnectedComponent b U C :=
    (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset hb hlf).mpr ⟨hC_irr, le_rfl⟩
  have hint : IsInternalEssentialComponent b U C := ⟨hscc, fun x hxC y hyU _ _ _ _ _ _ ↦
    asympEq_vertexWeight_of_communicates_realTransMat hb hlf (hC_irr.communicates hxC hyU)⟩
  have hnot_ess : ¬ IsEssentialClass (realTransMat b U) C := fun hess ↦
    h2_notU (hess.isClosedStateSet.mem_of_adjStep (by simp [C]) hadj12)
  have hπ := isTransitionMatrix_realTransMat hg U
  have htr : ∀ x ∈ C, IsTransientVertex b U x := fun x hxC ↦ by
    rw [isTransientVertex_iff, isTransientState_iff, hπ.isRecurrentState_iff_forall_reaches]
    refine fun hall ↦ h2_notU (mem_of_reaches_realTransMat hxC (hall 2 ?_))
    rcases hxC with rfl | rfl
    · exact hadj01.reaches.trans hadj12.reaches
    · exact hadj12.reaches
  exact ⟨Hyperreal.not_archimedean, hg, Set.toFinite C, hint, hnot_ess, htr⟩

end Counterexamples

end Papers.arxiv_2406_17344

end
