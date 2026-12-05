module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.SimplicialLines
public import Papers.arxiv_2412_10963.MonoidAndVertexUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# The CHSH Scenario, Non-Signaling Equations, Bell Inequalities, and PR Boxes

Formalizes the CHSH measurement space $X = C_4$ (`ex:CHSHScenarioo`), cyclic gluing relations
(`eq:Howgluieddd`), non-signaling marginal equations, the eight CHSH Bell inequalities
(`eq:CHSHineq`), $p_+/p_-$ (`eq:p+p-`) and their average-group identification, and the family of
all eight contextual PR-box vertices (`ex:PRBoxxx`) from Sections 2.1–2.4 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.chshSSet`, `Papers.arxiv_2412_10963.chshVertex`,
  `Papers.arxiv_2412_10963.chshEdge`, `Papers.arxiv_2412_10963.chshσ₁`,
  `Papers.arxiv_2412_10963.chshσ₂`, `Papers.arxiv_2412_10963.chshσ₃`,
  `Papers.arxiv_2412_10963.chshσ₄`, `Papers.arxiv_2412_10963.chshDeltaHomEquiv`,
  `Papers.arxiv_2412_10963.chshLine3Incl`, `Papers.arxiv_2412_10963.chshLine2Incl`: CHSH
  measurement space, gluing relations, and sub-line inclusions.
- `Papers.arxiv_2412_10963.chsh_nonsignaling`, `Papers.arxiv_2412_10963.chshInequalities`,
  `Papers.arxiv_2412_10963.chshCorr`: non-signaling identities, the eight CHSH inequalities, and
  edge correlation.
- `Papers.arxiv_2412_10963.pPlus`, `Papers.arxiv_2412_10963.pMinus`,
  `Papers.arxiv_2412_10963.pPlus_eq_map_avgId`,
  `Papers.arxiv_2412_10963.pMinus_eq_map_avgShift`,
  `Papers.arxiv_2412_10963.chshEdgeDist`, `Papers.arxiv_2412_10963.prBox`,
  `Papers.arxiv_2412_10963.prBoxFamily`, `Papers.arxiv_2412_10963.prBoxFamily_injective`,
  `Papers.arxiv_2412_10963.isVertex_prBoxFamily`:
  $p_+$, $p_-$, and the eight PR-box vertices.

## Source correspondence

- Sections 2.1–2.4 of `main.tex`
  (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite

/-- The CHSH measurement space $X = C_4$ consisting of four generating $1$-simplices glued
cyclically. -/
@[expose]
def chshSSet : SSet.{0} := cycleSSet 4

theorem chshSSet_def : chshSSet = cycleSSet 4 := by rfl

/-- The $e$-th vertex of the CHSH measurement space ($e \in \mathbb{Z}_4$). -/
@[expose]
def chshVertex (e : ZMod 4) : chshSSet _⦋0⦌ := cycleVertex 4 e

/-- The $e$-th generating edge of the CHSH measurement space ($e \in \mathbb{Z}_4$). -/
@[expose]
def chshEdge (e : ZMod 4) : chshSSet _⦋1⦌ := cycleEdge 4 e

/-- First generating $1$-simplex $\sigma_1$ of the CHSH measurement space. -/
def chshσ₁ : chshSSet _⦋1⦌ := chshEdge 0

/-- Second generating $1$-simplex $\sigma_2$ of the CHSH measurement space. -/
def chshσ₂ : chshSSet _⦋1⦌ := chshEdge 1

/-- Third generating $1$-simplex $\sigma_3$ of the CHSH measurement space. -/
def chshσ₃ : chshSSet _⦋1⦌ := chshEdge 2

/-- Fourth generating $1$-simplex $\sigma_4$ of the CHSH measurement space. -/
def chshσ₄ : chshSSet _⦋1⦌ := chshEdge 3

theorem chshσ₁_def : chshσ₁ = chshEdge 0 := by rfl
theorem chshσ₂_def : chshσ₂ = chshEdge 1 := by rfl
theorem chshσ₃_def : chshσ₃ = chshEdge 2 := by rfl
theorem chshσ₄_def : chshσ₄ = chshEdge 3 := by rfl

@[simp, grind =]
theorem chshEdge_δ_zero (e : ZMod 4) : chshSSet.δ 0 (chshEdge e) = chshVertex (e + 1) :=
  cycleEdge_δ_zero 4 e

@[simp, grind =]
theorem chshEdge_δ_one (e : ZMod 4) : chshSSet.δ 1 (chshEdge e) = chshVertex e :=
  cycleEdge_δ_one 4 e

/-- Gluing relation $d_0(\sigma_1) = d_1(\sigma_2)$ in the CHSH measurement space. -/
theorem chsh_gluing_12 : chshSSet.δ 0 chshσ₁ = chshSSet.δ 1 chshσ₂ := by
  simp [chshσ₁, chshσ₂]

/-- Gluing relation $d_0(\sigma_2) = d_1(\sigma_3)$ in the CHSH measurement space. -/
theorem chsh_gluing_23 : chshSSet.δ 0 chshσ₂ = chshSSet.δ 1 chshσ₃ := by
  simp [chshσ₂, chshσ₃]; rfl

/-- Gluing relation $d_0(\sigma_3) = d_1(\sigma_4)$ in the CHSH measurement space. -/
theorem chsh_gluing_34 : chshSSet.δ 0 chshσ₃ = chshSSet.δ 1 chshσ₄ := by
  simp [chshσ₃, chshσ₄]; rfl

/-- Gluing relation $d_0(\sigma_4) = d_1(\sigma_1)$ in the CHSH measurement space. -/
theorem chsh_gluing_41 : chshSSet.δ 0 chshσ₄ = chshSSet.δ 1 chshσ₁ := by
  simp [chshσ₄, chshσ₁]; rfl

/-- The CHSH measurement space is connected. -/
theorem isConnectedSSet_chshSSet : IsConnectedSSet chshSSet := isConnectedSSet_cycleSSet 4

/-- The CHSH measurement space is finitely generated. -/
theorem isFinitelyGeneratedSSet_chshSSet : IsFinitelyGeneratedSSet chshSSet :=
  isFinitelyGeneratedSSet_cycleSSet 4

/-- Two simplicial distributions on the CHSH measurement space are equal if they agree on all four
generating edges $\sigma_e$ ($e \in \mathbb{Z}_4$). -/
theorem sDist_chsh_ext_edge {Y : SSet.{0}} {p q : sDist chshSSet Y}
    (h : ∀ e : ZMod 4, p.app (op ⦋1⦌) (chshEdge e) = q.app (op ⦋1⦌) (chshEdge e)) : p = q :=
  sDist_cycle_ext_edge h

/-- Simplicial maps from the CHSH measurement space to $\Delta_{\mathbb{Z}_m}$ correspond
bijectively to vertex assignments $\mathbb{Z}_4 \to \mathbb{Z}_m$. -/
def chshDeltaHomEquiv (m : ℕ) : (chshSSet ⟶ deltaZMod m) ≃ (ZMod 4 → ZMod m) :=
  cycleDeltaHomEquiv 4 m

@[simp, grind =]
theorem chshDeltaHomEquiv_apply (m : ℕ) (φ : chshSSet ⟶ deltaZMod m) (e : ZMod 4) :
    chshDeltaHomEquiv m φ e = φ.app (op ⦋0⦌) (chshVertex e) 0 :=
  cycleDeltaHomEquiv_apply 4 m φ e

@[simp, grind =]
theorem chshDeltaHomEquiv_symm_app_edge (m : ℕ) (f : ZMod 4 → ZMod m) (e : ZMod 4) :
    ((chshDeltaHomEquiv m).symm f).app (op ⦋1⦌) (chshEdge e) = deltaZMod1 (f e) (f (e + 1)) :=
  cycleDeltaHomEquiv_symm_app_edge 4 m f e

/-- Canonical inclusion $L^{(3)} \hookrightarrow C_4$ onto edges $\sigma_1, \sigma_2, \sigma_3$. -/
def chshLine3Incl : lineSSet 3 ⟶ chshSSet := lineToCycleIncl (by decide : 3 < 4)

/-- Canonical inclusion $L^{(2)} \hookrightarrow C_4$ onto edges $\sigma_1, \sigma_2$. -/
def chshLine2Incl : lineSSet 2 ⟶ chshSSet := lineToCycleIncl (by decide : 2 < 4)

theorem mono_chshLine3Incl : Mono chshLine3Incl := mono_lineToCycleIncl (by decide : 3 < 4)

theorem mono_chshLine2Incl : Mono chshLine2Incl := mono_lineToCycleIncl (by decide : 2 < 4)

@[simp, grind =]
theorem chshLine3Incl_edge (r : Fin 3) :
    chshLine3Incl.app (op ⦋1⦌) (lineEdge 3 r) = chshEdge (r.val : ZMod 4) :=
  lineToCycleIncl_edge (by decide : 3 < 4) r

@[simp, grind =]
theorem chshLine2Incl_edge (r : Fin 2) :
    chshLine2Incl.app (op ⦋1⦌) (lineEdge 2 r) = chshEdge (r.val : ZMod 4) :=
  lineToCycleIncl_edge (by decide : 2 < 4) r

@[simp, grind =]
theorem chshLine3Incl_vertex (v : Fin 4) :
    chshLine3Incl.app (op ⦋0⦌) (lineVertex 3 v) = chshVertex (v.val : ZMod 4) :=
  lineToCycleIncl_vertex (by decide : 3 < 4) v

@[simp, grind =]
theorem chshLine2Incl_vertex (v : Fin 3) :
    chshLine2Incl.app (op ⦋0⦌) (lineVertex 2 v) = chshVertex (v.val : ZMod 4) :=
  lineToCycleIncl_vertex (by decide : 2 < 4) v

private local instance instFintypeDeltaZMod2 (n : ℕ) : Fintype ((deltaZMod 2) _⦋n⦌) :=
  inferInstanceAs (Fintype (Fin (n + 1) → ZMod 2))

private local instance instDecidableEqDeltaZMod2 (n : ℕ) : DecidableEq ((deltaZMod 2) _⦋n⦌) :=
  inferInstanceAs (DecidableEq (Fin (n + 1) → ZMod 2))

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Marginalization formula $p_{d_0(\sigma_e)}(a) = p_{\sigma_e}^{0a} + p_{\sigma_e}^{1a}$ for a
simplicial distribution on the CHSH scenario $(X, \Delta_{\mathbb{Z}_2})$. -/
theorem chsh_prob_δ_zero (p : sDist chshSSet (deltaZMod 2)) (e : ZMod 4) (a : ZMod 2) :
    p.prob (chshSSet.δ 0 (chshEdge e)) (deltaZMod0 a) =
      p.prob (chshEdge e) (deltaZMod1 0 a) + p.prob (chshEdge e) (deltaZMod1 1 a) := by
  rw [sDist.prob_def, sDist.prob_def, sDist.prob_def, sDist.app_δ,
    Convexity.StdSimplex.weights_map_apply]
  have hfilter : Finset.univ.filter (fun y : (deltaZMod 2) _⦋1⦌ ↦
      (deltaZMod 2).δ 0 y = deltaZMod0 a) = {deltaZMod1 0 a, deltaZMod1 1 a} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy; have hy1 : y 1 = a := congrFun hy 0
      rcases zmod2_eq_zero_or_one (y 0) with h0 | h0
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, hy1])
      · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [h0, hy1])
    · rintro (rfl | rfl) <;> exact deltaZMod1_δ_zero _ _
  rw [hfilter, Finset.sum_pair]
  exact fun h ↦ by have h0 := congrFun h 0; simp at h0

/-- Marginalization formula $p_{d_1(\sigma_e)}(a) = p_{\sigma_e}^{a0} + p_{\sigma_e}^{a1}$ for a
simplicial distribution on the CHSH scenario $(X, \Delta_{\mathbb{Z}_2})$. -/
theorem chsh_prob_δ_one (p : sDist chshSSet (deltaZMod 2)) (e : ZMod 4) (a : ZMod 2) :
    p.prob (chshSSet.δ 1 (chshEdge e)) (deltaZMod0 a) =
      p.prob (chshEdge e) (deltaZMod1 a 0) + p.prob (chshEdge e) (deltaZMod1 a 1) := by
  rw [sDist.prob_def, sDist.prob_def, sDist.prob_def, sDist.app_δ,
    Convexity.StdSimplex.weights_map_apply]
  have hfilter : Finset.univ.filter (fun y : (deltaZMod 2) _⦋1⦌ ↦
      (deltaZMod 2).δ 1 y = deltaZMod0 a) = {deltaZMod1 a 0, deltaZMod1 a 1} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy; have hy0 : y 0 = a := congrFun hy 0
      rcases zmod2_eq_zero_or_one (y 1) with h1 | h1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [hy0, h1])
      · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [hy0, h1])
    · rintro (rfl | rfl) <;> exact deltaZMod1_δ_one _ _
  rw [hfilter, Finset.sum_pair]
  exact fun h ↦ by have h1 := congrFun h 1; simp at h1

/-- General non-signaling marginal identity along the cyclic gluing of the CHSH scenario:
$p_{\sigma_e}^{0a} + p_{\sigma_e}^{1a} = p_{\sigma_{e+1}}^{a0} + p_{\sigma_{e+1}}^{a1}$. -/
theorem chsh_nonsignaling (p : sDist chshSSet (deltaZMod 2)) (e : ZMod 4) (a : ZMod 2) :
    p.prob (chshEdge e) (deltaZMod1 0 a) + p.prob (chshEdge e) (deltaZMod1 1 a) =
      p.prob (chshEdge (e + 1)) (deltaZMod1 a 0) + p.prob (chshEdge (e + 1)) (deltaZMod1 a 1) := by
  rw [← chsh_prob_δ_zero p e a, ← chsh_prob_δ_one p (e + 1) a, chshEdge_δ_zero, chshEdge_δ_one]

/-- Non-signaling identities for outcome $a = 0$ on the four edges of the CHSH scenario. -/
theorem chsh_nonsignaling_zero (p : sDist chshSSet (deltaZMod 2)) :
    (p.prob chshσ₁ (deltaZMod1 0 0) + p.prob chshσ₁ (deltaZMod1 1 0) =
        p.prob chshσ₂ (deltaZMod1 0 0) + p.prob chshσ₂ (deltaZMod1 0 1)) ∧
      (p.prob chshσ₂ (deltaZMod1 0 0) + p.prob chshσ₂ (deltaZMod1 1 0) =
        p.prob chshσ₃ (deltaZMod1 0 0) + p.prob chshσ₃ (deltaZMod1 0 1)) ∧
      (p.prob chshσ₃ (deltaZMod1 0 0) + p.prob chshσ₃ (deltaZMod1 1 0) =
        p.prob chshσ₄ (deltaZMod1 0 0) + p.prob chshσ₄ (deltaZMod1 0 1)) ∧
      (p.prob chshσ₄ (deltaZMod1 0 0) + p.prob chshσ₄ (deltaZMod1 1 0) =
        p.prob chshσ₁ (deltaZMod1 0 0) + p.prob chshσ₁ (deltaZMod1 0 1)) :=
  ⟨chsh_nonsignaling p 0 0, chsh_nonsignaling p 1 0,
    chsh_nonsignaling p 2 0, chsh_nonsignaling p 3 0⟩

/-! ### 3. CHSH Bell Inequalities, $p_+$, $p_-$, and PR Boxes -/

private lemma deltaZMod1_eq_iff {m : ℕ} {a b c d : ZMod m} :
    deltaZMod1 a b = deltaZMod1 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩

private lemma deltaZMod1_eta {m : ℕ} (y : (deltaZMod m) _⦋1⦌) : y = deltaZMod1 (y 0) (y 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma zmod4_ne_01 : (0 : ZMod 4) ≠ 1 := by decide
private lemma zmod4_ne_02 : (0 : ZMod 4) ≠ 2 := by decide
private lemma zmod4_ne_03 : (0 : ZMod 4) ≠ 3 := by decide
private lemma zmod4_ne_12 : (1 : ZMod 4) ≠ 2 := by decide
private lemma zmod4_ne_13 : (1 : ZMod 4) ≠ 3 := by decide
private lemma zmod4_ne_23 : (2 : ZMod 4) ≠ 3 := by decide

private lemma zmod4_cases (e : ZMod 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma sum_deltaZMod0 (g : (deltaZMod 2) _⦋0⦌ → ℝ) :
    ∑ y : (deltaZMod 2) _⦋0⦌, g y = g (deltaZMod0 0) + g (deltaZMod0 1) := by
  have huniv : (Finset.univ : Finset ((deltaZMod 2) _⦋0⦌)) = {deltaZMod0 0, deltaZMod0 1} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_eq_zero_or_one (y 0) with h | h
    · exact Or.inl (funext fun i ↦ by fin_cases i; exact h)
    · exact Or.inr (funext fun i ↦ by fin_cases i; exact h)
  rw [huniv, Finset.sum_pair]
  exact fun h ↦ absurd (congrFun h 0) (by decide)

private lemma sum_deltaZMod1 (g : (deltaZMod 2) _⦋1⦌ → ℝ) :
    ∑ y : (deltaZMod 2) _⦋1⦌, g y =
      g (deltaZMod1 0 0) + g (deltaZMod1 0 1) + g (deltaZMod1 1 0) + g (deltaZMod1 1 1) := by
  have huniv : (Finset.univ : Finset ((deltaZMod 2) _⦋1⦌)) =
      {deltaZMod1 0 0, deltaZMod1 0 1, deltaZMod1 1 0, deltaZMod1 1 1} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [deltaZMod1_eta y]
    rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;> simp [h0, h1]
  rw [huniv, Finset.sum_insert (by simp [deltaZMod1_eq_iff]),
    Finset.sum_insert (by simp [deltaZMod1_eq_iff]),
    Finset.sum_pair (by simp [deltaZMod1_eq_iff])]
  ring

theorem chsh_edge_prob_sum (p : sDist chshSSet (deltaZMod 2)) (e : ZMod 4) :
    p.prob (chshEdge e) (deltaZMod1 0 0) + p.prob (chshEdge e) (deltaZMod1 0 1) +
      p.prob (chshEdge e) (deltaZMod1 1 0) + p.prob (chshEdge e) (deltaZMod1 1 1) = 1 := by
  rw [← sum_deltaZMod1 (fun y ↦ p.prob (chshEdge e) y)]; simp [sDist.prob_def]

private def chshSignedTerms (k : ZMod 4) (s : ℝ) : List (BellTerm chshSSet (deltaZMod 2)) :=
  let c (e : ZMod 4) : ℝ := if e = k then -s else s
  [⟨1, c 0, chshσ₁, deltaZMod1 0 0⟩, ⟨1, c 0, chshσ₁, deltaZMod1 1 1⟩,
   ⟨1, c 1, chshσ₂, deltaZMod1 0 0⟩, ⟨1, c 1, chshσ₂, deltaZMod1 1 1⟩,
   ⟨1, c 2, chshσ₃, deltaZMod1 0 0⟩, ⟨1, c 2, chshσ₃, deltaZMod1 1 1⟩,
   ⟨1, c 3, chshσ₄, deltaZMod1 0 0⟩, ⟨1, c 3, chshσ₄, deltaZMod1 1 1⟩]

/-- The eight CHSH Bell inequalities (`eq:CHSHineq`): indices `0..3` are the four upper bounds
$\le 2$ (with minus sign on $\sigma_4, \sigma_3, \sigma_2, \sigma_1$ respectively), and indices
`4..7` are the corresponding four lower bounds $0 \le \cdots$ written as $-\cdots \le 0$. -/
def chshInequalities (r : Fin 8) : BellInequality chshSSet (deltaZMod 2) :=
  let k : ZMod 4 := 3 - (r.val : ZMod 4)
  if r.val < 4 then ⟨chshSignedTerms k 1, 2⟩ else ⟨chshSignedTerms k (-1), 0⟩

/-- Edge correlation $C_e(p) = p_{\sigma_e}^{00} + p_{\sigma_e}^{11}$ on the CHSH scenario. -/
@[expose]
def chshCorr (p : sDist chshSSet (deltaZMod 2)) (e : ZMod 4) : ℝ :=
  p.prob (chshEdge e) (deltaZMod1 0 0) + p.prob (chshEdge e) (deltaZMod1 1 1)

theorem chshCorr_def (p : sDist chshSSet (deltaZMod 2)) (e : ZMod 4) :
    chshCorr p e =
      p.prob (chshEdge e) (deltaZMod1 0 0) + p.prob (chshEdge e) (deltaZMod1 1 1) := by rfl

/-- The $k$-th CHSH correlation expression $\sum_{e} \pm c_e(p)$ with negative sign at edge $k$. -/
@[expose]
def chshExpr (k : ZMod 4) (p : sDist chshSSet (deltaZMod 2)) : ℝ :=
  (if (0 : ZMod 4) = k then -1 else 1) * chshCorr p 0 +
    (if (1 : ZMod 4) = k then -1 else 1) * chshCorr p 1 +
    (if (2 : ZMod 4) = k then -1 else 1) * chshCorr p 2 +
    (if (3 : ZMod 4) = k then -1 else 1) * chshCorr p 3

theorem chshExpr_def (k : ZMod 4) (p : sDist chshSSet (deltaZMod 2)) :
    chshExpr k p =
      (if (0 : ZMod 4) = k then -1 else 1) * chshCorr p 0 +
        (if (1 : ZMod 4) = k then -1 else 1) * chshCorr p 1 +
        (if (2 : ZMod 4) = k then -1 else 1) * chshCorr p 2 +
        (if (3 : ZMod 4) = k then -1 else 1) * chshCorr p 3 := by rfl

theorem chshInequalities_lhs (r : Fin 8) (p : sDist chshSSet (deltaZMod 2)) :
    (chshInequalities r).lhs p =
      (if r.val < 4 then (1 : ℝ) else -1) * chshExpr (3 - (r.val : ZMod 4)) p := by
  dsimp only [chshInequalities, chshSignedTerms, chshExpr, chshCorr]
  split_ifs <;> simp [BellInequality.lhs_def, chshσ₁, chshσ₂, chshσ₃, chshσ₄] <;> ring

theorem chshInequalities_bound (r : Fin 8) :
    (chshInequalities r).bound = if r.val < 4 then (2 : ℝ) else 0 := by
  dsimp only [chshInequalities]; split_ifs <;> rfl

private noncomputable def pEdge (s : ZMod 2) : Convexity.StdSimplex ℝ ((deltaZMod 2) _⦋1⦌) where
  weights := Finsupp.onFinset Finset.univ
    (fun y ↦ if y 0 + y 1 = s then (1 / 2 : ℝ) else 0) (fun _ _ ↦ Finset.mem_univ _)
  nonneg y := by change 0 ≤ if y 0 + y 1 = s then (1 / 2 : ℝ) else 0; split_ifs <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), sum_deltaZMod1]
    change (if (0 : ZMod 2) + 0 = s then (1 / 2 : ℝ) else 0) +
        (if (0 : ZMod 2) + 1 = s then (1 / 2 : ℝ) else 0) +
        (if (1 : ZMod 2) + 0 = s then (1 / 2 : ℝ) else 0) +
        (if (1 : ZMod 2) + 1 = s then (1 / 2 : ℝ) else 0) = 1
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num

/-- The correlated distribution $p_+$ on $(\Delta_{\mathbb{Z}_2})_1$ assigning weight $1/2$ to
$(0, 0)$ and $(1, 1)$ and weight $0$ to $(0, 1)$ and $(1, 0)$ (`eq:p+p-`). -/
noncomputable def pPlus : Convexity.StdSimplex ℝ ((deltaZMod 2) _⦋1⦌) := pEdge 0

/-- The anti-correlated distribution $p_-$ on $(\Delta_{\mathbb{Z}_2})_1$ assigning weight $1/2$
to $(0, 1)$ and $(1, 0)$ and weight $0$ to $(0, 0)$ and $(1, 1)$ (`eq:p+p-`). -/
noncomputable def pMinus : Convexity.StdSimplex ℝ ((deltaZMod 2) _⦋1⦌) := pEdge 1

@[simp, grind =]
theorem pPlus_weights (a b : ZMod 2) :
    pPlus.weights (deltaZMod1 a b) = if a + b = 0 then (1 / 2 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem pMinus_weights (a b : ZMod 2) :
    pMinus.weights (deltaZMod1 a b) = if a + b = 1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Identification of $p_+$ with the identity element $I = S^0$ of the average group for
$m = 2$. -/
theorem pPlus_eq_map_avgId :
    pPlus = (avgId 2).map (fun x : ZMod 2 × ZMod 2 ↦ deltaZMod1 x.1 x.2) := by
  ext y
  have hy : y = deltaZMod1 (y 0) (y 1) := funext fun i ↦ by fin_cases i <;> rfl
  rw [hy]
  have hinj : Function.Injective (fun x : ZMod 2 × ZMod 2 ↦ deltaZMod1 x.1 x.2) := fun _ _ h ↦
    Prod.ext (congrFun h 0) (congrFun h 1)
  have hmap := Convexity.StdSimplex.weights_map_apply_of_injective hinj (avgId 2) (y 0, y 1)
  rw [hmap, pPlus_weights, avgId_def, avgElem_weights_apply]
  rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
    simp [h0, h1, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Identification of $p_-$ with the shift generator $S = S^1$ of the average group for
$m = 2$. -/
theorem pMinus_eq_map_avgShift :
    pMinus = (avgShift 2).map (fun x : ZMod 2 × ZMod 2 ↦ deltaZMod1 x.1 x.2) := by
  ext y
  have hy : y = deltaZMod1 (y 0) (y 1) := funext fun i ↦ by fin_cases i <;> rfl
  rw [hy]
  have hinj : Function.Injective (fun x : ZMod 2 × ZMod 2 ↦ deltaZMod1 x.1 x.2) := fun _ _ h ↦
    Prod.ext (congrFun h 0) (congrFun h 1)
  have hmap := Convexity.StdSimplex.weights_map_apply_of_injective hinj (avgShift 2) (y 0, y 1)
  rw [hmap, pMinus_weights, avgShift_def, avgElem_weights_apply]
  rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
    simp [h0, h1, show (1 : ZMod 2) + 1 = 0 by decide]

private noncomputable def unifZMod2 : Convexity.StdSimplex ℝ ((deltaZMod 2) _⦋0⦌) where
  weights := Finsupp.onFinset Finset.univ (fun _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := by change (0 : ℝ) ≤ 1 / 2; norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), sum_deltaZMod0]
    change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num

private lemma pEdge_map_δ (s : ZMod 2) (i : Fin 2) :
    (pEdge s).map ((deltaZMod 2).δ i) = unifZMod2 := by
  ext y
  have hy : y = deltaZMod0 (y 0) := funext fun j ↦ by fin_cases j; rfl
  rw [hy, Convexity.StdSimplex.weights_map_apply, Finset.sum_filter, sum_deltaZMod1]
  have hne : deltaZMod0 (0 : ZMod 2) ≠ deltaZMod0 1 := fun h ↦ absurd (congrFun h 0) (by decide)
  change (if (deltaZMod 2).δ i (deltaZMod1 0 0) = deltaZMod0 (y 0) then
        (pEdge s).weights (deltaZMod1 0 0) else 0) +
      (if (deltaZMod 2).δ i (deltaZMod1 0 1) = deltaZMod0 (y 0) then
        (pEdge s).weights (deltaZMod1 0 1) else 0) +
      (if (deltaZMod 2).δ i (deltaZMod1 1 0) = deltaZMod0 (y 0) then
        (pEdge s).weights (deltaZMod1 1 0) else 0) +
      (if (deltaZMod 2).δ i (deltaZMod1 1 1) = deltaZMod0 (y 0) then
        (pEdge s).weights (deltaZMod1 1 1) else 0) = 1 / 2
  have hw : ∀ a b : ZMod 2, (pEdge s).weights (deltaZMod1 a b) =
      if a + b = s then (1 / 2 : ℝ) else 0 := fun _ _ ↦ rfl
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> fin_cases i <;>
    rcases zmod2_eq_zero_or_one (y 0) with h | h <;>
    simp [deltaZMod1_δ_zero, deltaZMod1_δ_one, hw, h, hne, hne.symm,
      show (1 : ZMod 2) + 1 = 0 by decide]

/-- Simplicial distribution on the CHSH scenario assigning `pPlus` (`f e = false`) or `pMinus`
(`f e = true`) to edge $\sigma_e$ ($e \in \mathbb{Z}_4$) and the uniform distribution on
$\mathbb{Z}_2$ to every vertex. -/
noncomputable def chshEdgeDist (f : ZMod 4 → Bool) : sDist chshSSet (deltaZMod 2) where
  app m := ↾fun x ↦
    match x with
    | .vertex _ => unifZMod2.map ((deltaZMod 2).map (SimplexCategory.const m.unop ⦋0⦌ 0).op)
    | .edge e α _ _ =>
      let θ : m.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk α
      (if f e then pMinus else pPlus).map ((deltaZMod 2).map θ.op)
  naturality m₁ m₂ g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases x with
    | vertex v =>
      change unifZMod2.map ((deltaZMod 2).map (SimplexCategory.const m₂.unop ⦋0⦌ 0).op) =
        (unifZMod2.map ((deltaZMod 2).map (SimplexCategory.const m₁.unop ⦋0⦌ 0).op)).map
          ((deltaZMod 2).map g)
      rw [Convexity.StdSimplex.map_map]
      have hcomp : SimplexCategory.const m₂.unop ⦋0⦌ 0 =
          g.unop ≫ SimplexCategory.const m₁.unop ⦋0⦌ 0 :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.eq_zero _))
      rw [hcomp, op_comp, (deltaZMod 2).map_comp]; rfl
    | edge e α h0 hlast =>
      let P : Convexity.StdSimplex ℝ ((deltaZMod 2) _⦋1⦌) := if f e then pMinus else pPlus
      let θ : m₁.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk α
      have hPδ : ∀ i : Fin 2, P.map ((deltaZMod 2).δ i) = unifZMod2 := fun i ↦ by
        dsimp only [P]; cases f e <;> [exact pEdge_map_δ 0 i; exact pEdge_map_δ 1 i]
      have hstep : ∀ i : Fin 2, g.unop ≫ θ =
          SimplexCategory.const m₂.unop ⦋0⦌ 0 ≫ SimplexCategory.δ i →
          unifZMod2.map ((deltaZMod 2).map (SimplexCategory.const m₂.unop ⦋0⦌ 0).op) =
            P.map ((deltaZMod 2).map g ∘ (deltaZMod 2).map θ.op) := fun i hfac ↦ by
        rw [← hPδ i, Convexity.StdSimplex.map_map]
        exact congrArg (fun h ↦ P.map h) (funext fun y ↦ by
          change ((deltaZMod 2).map (SimplexCategory.const m₂.unop ⦋0⦌ 0 ≫
              SimplexCategory.δ i).op) y = ((deltaZMod 2).map (g.unop ≫ θ).op) y
          rw [hfac])
      change (match CycleSimplex.map g.unop (.edge e α h0 hlast) with
          | .vertex _ =>
            unifZMod2.map ((deltaZMod 2).map (SimplexCategory.const m₂.unop ⦋0⦌ 0).op)
          | .edge e' α' _ _ =>
            let θ' : m₂.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk α'
            (if f e' then pMinus else pPlus).map ((deltaZMod 2).map θ'.op)) =
        (P.map ((deltaZMod 2).map θ.op)).map ((deltaZMod 2).map g)
      rw [Convexity.StdSimplex.map_map]
      simp only [CycleSimplex.map_edge, OrderHom.comp_coe, Function.comp_apply]
      by_cases h1 : α (g.unop.toOrderHom (Fin.last m₂.unop.len)) = 0
      · simp only [h1, ↓reduceDIte]
        refine hstep 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
        change α (g.unop.toOrderHom i) = 0
        exact le_antisymm (h1 ▸ α.monotone (g.unop.toOrderHom.monotone (Fin.le_last i)))
          (Fin.zero_le _)
      · by_cases h2 : α (g.unop.toOrderHom 0) = 1
        · simp only [h1, h2, ↓reduceDIte]
          refine hstep 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
          change α (g.unop.toOrderHom i) = 1
          have hge : 1 ≤ (α (g.unop.toOrderHom i) : ℕ) :=
            Fin.le_def.1 (h2 ▸ α.monotone (g.unop.toOrderHom.monotone (Fin.zero_le i)))
          have := (α (g.unop.toOrderHom i)).isLt
          exact Fin.ext (by omega)
        · simp only [h1, h2, ↓reduceDIte]
          have hfac : (SimplexCategory.Hom.mk (α.comp g.unop.toOrderHom) : m₂.unop ⟶ ⦋1⦌) =
              g.unop ≫ θ := rfl
          rw [hfac, op_comp, (deltaZMod 2).map_comp]; rfl

@[simp, grind =]
theorem chshEdgeDist_edge (f : ZMod 4 → Bool) (e : ZMod 4) :
    (chshEdgeDist f).app (op ⦋1⦌) (chshEdge e) = if f e then pMinus else pPlus := by
  dsimp only [chshEdgeDist, chshEdge]
  rw [cycleEdge_def]
  let θ : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk OrderHom.id
  change (if f e then pMinus else pPlus).map ((deltaZMod 2).map θ.op) = _
  rw [show θ = 𝟙 ⦋1⦌ from rfl, op_id, (deltaZMod 2).map_id]
  exact Convexity.StdSimplex.map_id _

@[simp, grind =]
theorem chshEdgeDist_prob_edge (f : ZMod 4 → Bool) (e : ZMod 4) (a b : ZMod 2) :
    (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a b) =
      if f e then (if a + b = 1 then (1 / 2 : ℝ) else 0)
      else (if a + b = 0 then (1 / 2 : ℝ) else 0) := by
  rw [sDist.prob_def, chshEdgeDist_edge]; cases f e <;> simp

/-- The canonical PR box (`ex:PRBoxxx`): $p_{\sigma_1} = p_+$ and
$p_{\sigma_2} = p_{\sigma_3} = p_{\sigma_4} = p_-$. -/
noncomputable def prBox : sDist chshSSet (deltaZMod 2) :=
  chshEdgeDist (fun e ↦ decide (e ≠ 0))

/-- The family of all eight PR boxes on the CHSH scenario, indexed so that `prBoxFamily r`
violates `chshInequalities r` and `prBoxFamily 7 = prBox`. -/
noncomputable def prBoxFamily (r : Fin 8) : sDist chshSSet (deltaZMod 2) :=
  chshEdgeDist (fun e ↦
    if r.val < 4 then decide (e = 3 - (r.val : ZMod 4))
    else decide (e ≠ 3 - (r.val : ZMod 4)))

theorem prBoxFamily_seven : prBoxFamily 7 = prBox := by
  apply sDist_chsh_ext_edge
  intro e
  rw [prBoxFamily, prBox, chshEdgeDist_edge, chshEdgeDist_edge]
  simp [show (3 - 7 : ZMod 4) = 0 by decide]

/-- All eight PR boxes in `prBoxFamily` are pairwise distinct. -/
theorem prBoxFamily_injective : Function.Injective prBoxFamily := by
  intro r₁ r₂ h
  have hbool : ∀ e : ZMod 4,
      (if r₁.val < 4 then decide (e = 3 - (r₁.val : ZMod 4))
        else decide (e ≠ 3 - (r₁.val : ZMod 4))) =
      (if r₂.val < 4 then decide (e = 3 - (r₂.val : ZMod 4))
        else decide (e ≠ 3 - (r₂.val : ZMod 4))) := fun e ↦ by
    have hp := congrArg (fun p : sDist chshSSet (deltaZMod 2) ↦
      p.prob (chshEdge e) (deltaZMod1 0 0)) h
    have h00 : (0 : ZMod 2) + 0 = 0 := by decide
    simp only [prBoxFamily, chshEdgeDist_prob_edge, h00, ↓reduceIte] at hp
    cases h1 : (if r₁.val < 4 then decide (e = 3 - (r₁.val : ZMod 4))
        else decide (e ≠ 3 - (r₁.val : ZMod 4))) <;>
      cases h2 : (if r₂.val < 4 then decide (e = 3 - (r₂.val : ZMod 4))
        else decide (e ≠ 3 - (r₂.val : ZMod 4))) <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    all_goals norm_num at hp
  clear h
  revert r₁ r₂ hbool
  decide

/-- Every PR box `prBoxFamily r` strictly violates the corresponding CHSH inequality
`chshInequalities r`. -/
theorem prBoxFamily_violates_chshInequalities (r : Fin 8) :
    ¬ (chshInequalities r).Holds (prBoxFamily r) := by
  rw [BellInequality.holds_iff, chshInequalities_lhs, chshInequalities_bound]
  have hcorr : ∀ (f : ZMod 4 → Bool) (e : ZMod 4),
      chshCorr (chshEdgeDist f) e = if f e then 0 else 1 := fun f e ↦ by
    have h00 : (0 : ZMod 2) + 0 = 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [chshCorr, chshEdgeDist_prob_edge, chshEdgeDist_prob_edge]
    cases f e
    · simp [h00, h11]; norm_num
    · simp [h00, h11]
  have h_eval : ∀ (k : ZMod 4),
      (chshExpr k (chshEdgeDist fun e ↦ decide (e = k)) = 3) ∧
        (chshExpr k (chshEdgeDist fun e ↦ decide (e ≠ k)) = -1) := fun k ↦ by
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> constructor <;>
      simp [chshExpr, hcorr, zmod4_ne_01, zmod4_ne_02, zmod4_ne_03, zmod4_ne_12, zmod4_ne_13,
        zmod4_ne_23, zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm,
        zmod4_ne_13.symm, zmod4_ne_23.symm] <;> norm_num
  by_cases hlt : r.val < 4
  · have heq : prBoxFamily r = chshEdgeDist (fun e ↦ decide (e = 3 - (r.val : ZMod 4))) := by
      simp [prBoxFamily, hlt]
    rw [heq]; simp only [hlt, ↓reduceIte, (h_eval _).1]; norm_num
  · have heq : prBoxFamily r = chshEdgeDist (fun e ↦ decide (e ≠ 3 - (r.val : ZMod 4))) := by
      simp [prBoxFamily, hlt]
    rw [heq]; simp only [hlt, ↓reduceIte, (h_eval _).2]; norm_num

private lemma isVertex_chshEdgeDist_of_odd (f : ZMod 4 → Bool)
    (hodd : xor (xor (f 0) (f 1)) (xor (f 2) (f 3)) = true) :
    IsVertex (chshEdgeDist f) := by
  rw [isVertex_iff]
  intro b c t ht0 ht1 hcomb
  have hzero : ∀ (d : sDist chshSSet (deltaZMod 2)),
      (∀ e a₁ a₂, (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 →
        d.prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0) → d = chshEdgeDist f := fun d hd ↦ by
    have hstep : ∀ e : ZMod 4, d.prob (chshVertex (e + 1)) (deltaZMod0 0) =
        if f e then 1 - d.prob (chshVertex e) (deltaZMod0 0)
        else d.prob (chshVertex e) (deltaZMod0 0) := fun e ↦ by
      have hm0 := chsh_prob_δ_zero d e 0; have hm1 := chsh_prob_δ_one d e 0
      rw [chshEdge_δ_zero] at hm0; rw [chshEdge_δ_one] at hm1
      have htot := chsh_edge_prob_sum d e
      cases hfe : f e
      · have := hd e 0 1 (by simp [hfe]); have := hd e 1 0 (by simp [hfe])
        simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · have := hd e 0 0 (by simp [hfe])
        have := hd e 1 1 (by simp [hfe, show (1 : ZMod 2) + 1 ≠ 1 by decide])
        simp only [↓reduceIte]; linarith
    have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
    rw [zero_add] at h0; rw [show (1 : ZMod 4) + 1 = 2 by decide] at h1
    rw [show (2 : ZMod 4) + 1 = 3 by decide] at h2; rw [show (3 : ZMod 4) + 1 = 0 by decide] at h3
    have hv0 : d.prob (chshVertex 0) (deltaZMod0 0) = 1 / 2 := by
      cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;> cases hf3 : f 3 <;>
        simp [hf0, hf1, hf2, hf3] at hodd h0 h1 h2 h3 <;> linarith
    have hv : ∀ e : ZMod 4, d.prob (chshVertex e) (deltaZMod0 0) = 1 / 2 := fun e ↦ by
      rcases zmod4_cases e with rfl | rfl | rfl | rfl
      · exact hv0
      · rw [h0, hv0]; cases f 0 <;> norm_num
      · rw [h1, h0, hv0]; cases f 0 <;> cases f 1 <;> norm_num
      · rw [h2, h1, h0, hv0]; cases f 0 <;> cases f 1 <;> cases f 2 <;> norm_num
    apply sDist_chsh_ext_edge
    intro e; ext y; rw [deltaZMod1_eta y]
    have hve := hv e
    have hm1 := chsh_prob_δ_one d e 0; rw [chshEdge_δ_one] at hm1
    have hm0 := chsh_prob_δ_zero d e 0; rw [chshEdge_δ_zero, hv (e + 1)] at hm0
    have htot := chsh_edge_prob_sum d e; have htot' := chsh_edge_prob_sum (chshEdgeDist f) e
    have heq : ∀ a b : ZMod 2, d.prob (chshEdge e) (deltaZMod1 a b) =
        (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a b) := fun a b ↦ by
      have h00 : d.prob (chshEdge e) (deltaZMod1 0 0) =
          (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 0 0) := by
        cases hfe : f e
        · have := hd e 0 1 (by simp [hfe]); simp [hfe]; linarith
        · have := hd e 0 0 (by simp [hfe]); simp [hfe, this]
      have h01 : d.prob (chshEdge e) (deltaZMod1 0 1) =
          (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 0 1) := by
        cases hfe : f e
        · have := hd e 0 1 (by simp [hfe]); simp [hfe, this]
        · have := hd e 0 0 (by simp [hfe]); simp [hfe]; linarith
      have h10 : d.prob (chshEdge e) (deltaZMod1 1 0) =
          (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 1 0) := by
        cases hfe : f e
        · have := hd e 1 0 (by simp [hfe]); simp [hfe, this]
        · have := hd e 0 0 (by simp [hfe]); simp [hfe]; linarith
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exact h00
      · exact h01
      · exact h10
      · linarith
    simpa [sDist.prob_def] using heq (y 0) (y 1)
  have hbc : ∀ e a₁ a₂, (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 →
      b.prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 ∧ c.prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 :=
    fun e a₁ a₂ hp0 ↦ by
      have hprob := congrArg (fun d : sDist chshSSet (deltaZMod 2) ↦
        d.prob (chshEdge e) (deltaZMod1 a₁ a₂)) hcomb
      rw [sDist.prob_convexCombPair, hp0] at hprob
      have := b.prob_nonneg (chshEdge e) (deltaZMod1 a₁ a₂)
      have := c.prob_nonneg (chshEdge e) (deltaZMod1 a₁ a₂)
      exact ⟨by nlinarith, by nlinarith⟩
  exact (hzero b fun e a₁ a₂ h ↦ (hbc e a₁ a₂ h).1).trans
    (hzero c fun e a₁ a₂ h ↦ (hbc e a₁ a₂ h).2).symm

/-- Every PR box `prBoxFamily r` is a vertex of $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_2})$. -/
theorem isVertex_prBoxFamily (r : Fin 8) : IsVertex (prBoxFamily r) := by
  apply isVertex_chshEdgeDist_of_odd; fin_cases r <;> decide

/-- The canonical PR box `prBox` is a vertex of $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_2})$. -/
theorem isVertex_prBox : IsVertex prBox := by
  rw [← prBoxFamily_seven]; exact isVertex_prBoxFamily 7

end Papers.arxiv_2412_10963
