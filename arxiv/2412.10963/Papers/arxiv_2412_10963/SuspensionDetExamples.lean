module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.SuspensionDetVertices
public import Papers.arxiv_2412_10963.CHSHScenario
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Section 5.2 Examples and Remark: CHSH Eq. (27), $\Sigma L^{(3)}$, and Closedness

Formalizes the remaining three compiled items from Section 5.2 of `arXiv:2412.10963v1`:

1. **CHSH / Barrett et al. Equation (27) (`chshBarrettEq27`)**: constructs the four deterministic
   distributions $\psi^{i,j}$ on the CHSH scenario $(C_4, \Delta_{\mathbb{Z}_2})$, computes the
   row averages $p^0 = p_+$ and $p^1 = p_-$ with explicit vertex supports
   $\mathrm{Vsupp}(p^j) = \{\delta^{\psi^{0,j}}, \delta^{\psi^{1,j}}\}$, verifies closedness,
   restriction along $L^{(3)} \hookrightarrow C_4$ to a complete collection with
   $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$,
   $B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, $h = 1$, uniform edge marginals under
   $\psi$, and concludes that `chshBarrettEq27` is a contextual vertex in
   $\mathrm{sDist}(\Sigma C_4, \Delta_{\mathbb{Z}_2})$.
2. **General $\Sigma L^{(3)}$ suspension vertex (`suspLine3DetVertex`)**: proves that every
   complete collection $\{\varphi^{i,j}\}$ on $L^{(3)}$ satisfies the $\psi^h$-balance identity,
   and when each row $\{\delta^{\varphi^{i,j}}\}_i$ is closed, yields a contextual vertex
   `suspLine3DetVertex` in $\mathrm{sDist}(\Sigma L^{(3)}, \Delta_{\mathbb{Z}_m})$ for $m \ge 2$.
3. **Closedness remark (`isClosedVertexSet_compDetCollectionExam` and non-closed $m=2$ example)**:
   proves that every row of Example `ex:compexam` is a closed set of vertices (and instantiates
   `suspLine3DetVertex` for odd $m \ge 3$), whereas `nonClosedExamPhi` on $(L^{(3)},
   \Delta_{\mathbb{Z}_2})$ is a complete collection whose $j = 0$ row is not closed, witnessed by
   `detDist nonClosedExamWitness`.

## Main declarations

- `Papers.arxiv_2412_10963.chshDetPsi`, `Papers.arxiv_2412_10963.chshDetRow`,
  `Papers.arxiv_2412_10963.vsupp_chshDetRow`,
  `Papers.arxiv_2412_10963.chshBarrettEq27`,
  `Papers.arxiv_2412_10963.isContextual_and_isVertex_chshBarrettEq27`: CHSH Eq. (27) example.
- `Papers.arxiv_2412_10963.iConvexComb_detDist_eq_sMapAct_psiH`,
  `Papers.arxiv_2412_10963.suspLine3DetVertex`,
  `Papers.arxiv_2412_10963.isVertex_suspLine3DetVertex`,
  `Papers.arxiv_2412_10963.isContextual_and_isVertex_suspLine3DetVertex`: general $\Sigma L^{(3)}$
  example.
- `Papers.arxiv_2412_10963.isClosedVertexSet_compDetCollectionExam`,
  `Papers.arxiv_2412_10963.suspLine3DetVertexCompExam`,
  `Papers.arxiv_2412_10963.nonClosedExamPhi`,
  `Papers.arxiv_2412_10963.isCompleteDetCollection_nonClosedExamPhi`,
  `Papers.arxiv_2412_10963.nonClosedExamWitness`,
  `Papers.arxiv_2412_10963.not_isClosedVertexSet_nonClosedExamPhi`: Section 5.2 closedness
  remark and $m = 2$ counterexample.

## Source correspondence

- Section 5.2 (lines 2739–2829) of `main.tex`
  (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite Convexity

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_cases (e : ZMod 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod4_ne_10 : (1 : ZMod 4) ≠ 0 := by decide
private lemma zmod4_ne_12 : (1 : ZMod 4) ≠ 2 := by decide
private lemma zmod4_ne_20 : (2 : ZMod 4) ≠ 0 := by decide
private lemma zmod4_ne_30 : (3 : ZMod 4) ≠ 0 := by decide
private lemma zmod4_ne_32 : (3 : ZMod 4) ≠ 2 := by decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma deltaZMod0_eta {m : ℕ} (y : (deltaZMod m) _⦋0⦌) : y = deltaZMod0 (y 0) :=
  funext fun i ↦ by fin_cases i; rfl

private lemma deltaZMod1_eta {m : ℕ} (y : (deltaZMod m) _⦋1⦌) : y = deltaZMod1 (y 0) (y 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma deltaZMod1_eq_iff {m : ℕ} {a b c d : ZMod m} :
    deltaZMod1 a b = deltaZMod1 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩

private lemma deltaZMod0_eq_iff {m : ℕ} {a b : ZMod m} :
    deltaZMod0 a = deltaZMod0 b ↔ a = b :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ by subst h; rfl⟩

private lemma line_prob_δ_zero {k m : ℕ} [NeZero m] (q : sDist (lineSSet k) (deltaZMod m))
    (r : Fin k) (a : ZMod m) :
    q.prob (lineVertex k r.succ) (deltaZMod0 a) =
      ∑ a' : ZMod m, q.prob (lineEdge k r) (deltaZMod1 a' a) := by
  rw [← lineEdge_δ_zero, sDist.prob_def, sDist.app_δ, StdSimplex.weights_map_apply]
  symm
  change _ = ∑ y ∈ Finset.univ.filter (fun y : (deltaZMod m) _⦋1⦌ ↦
      (deltaZMod m).δ 0 y = deltaZMod0 a), (q.app (op ⦋1⦌) (lineEdge k r)).weights y
  refine Finset.sum_nbij (fun a' : ZMod m ↦ deltaZMod1 a' a)
    (fun a' _ ↦ Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, deltaZMod1_δ_zero a' a⟩))
    (fun _ _ _ _ h ↦ (deltaZMod1_eq_iff.1 h).1)
    (fun y hy ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy1 : y 1 = a := congrFun hy 0
      exact ⟨y 0, Finset.mem_univ _, by rw [← hy1]; dsimp only; rw [← deltaZMod1_eta y]⟩)
    (fun a' _ ↦ sDist.prob_def q (lineEdge k r) (deltaZMod1 a' a))

private lemma line_prob_δ_one {k m : ℕ} [NeZero m] (q : sDist (lineSSet k) (deltaZMod m))
    (r : Fin k) (a : ZMod m) :
    q.prob (lineVertex k r.castSucc) (deltaZMod0 a) =
      ∑ b' : ZMod m, q.prob (lineEdge k r) (deltaZMod1 a b') := by
  rw [← lineEdge_δ_one, sDist.prob_def, sDist.app_δ, StdSimplex.weights_map_apply]
  symm
  change _ = ∑ y ∈ Finset.univ.filter (fun y : (deltaZMod m) _⦋1⦌ ↦
      (deltaZMod m).δ 1 y = deltaZMod0 a), (q.app (op ⦋1⦌) (lineEdge k r)).weights y
  refine Finset.sum_nbij (fun b' : ZMod m ↦ deltaZMod1 a b')
    (fun b' _ ↦ Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, deltaZMod1_δ_one a b'⟩))
    (fun _ _ _ _ h ↦ (deltaZMod1_eq_iff.1 h).2)
    (fun y hy ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy0 : y 0 = a := congrFun hy 0
      exact ⟨y 1, Finset.mem_univ _, by rw [← hy0]; dsimp only; rw [← deltaZMod1_eta y]⟩)
    (fun b' _ ↦ sDist.prob_def q (lineEdge k r) (deltaZMod1 a b'))

private lemma lineDeltaHom_app_coord {k m n : ℕ} (φ : lineSSet k ⟶ deltaZMod m)
    (x : (lineSSet k) _⦋n⦌) (t : Fin (n + 1)) :
    φ.app (op ⦋n⦌) x t = lineDeltaHomEquiv k m φ (x.1 t) := by
  have hnat := congrFun (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ t).op x) 0
  have hx : (lineSSet k).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ t).op x = lineVertex k (x.1 t) :=
    Subtype.ext (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j; simp [lineVertex_val]; rfl))
  rw [hx] at hnat
  exact hnat.symm.trans (lineDeltaHomEquiv_apply k m φ (x.1 t)).symm

/-! ### 1. CHSH / Barrett et al. Equation (27) Example -/

/-- Deterministic distributions $\psi^{i,j} \in \mathbf{sSet}(C_4, \Delta_{\mathbb{Z}_2})$
($i, j \in \mathbb{Z}_2$) on the CHSH scenario, assigning $(i, i+j)$ on $\sigma_1, \sigma_3$
and $(i+j, i)$ on $\sigma_2, \sigma_4$. -/
def chshDetPsi (i j : ZMod 2) : chshSSet ⟶ deltaZMod 2 :=
  (chshDeltaHomEquiv 2).symm (fun e : ZMod 4 ↦ if e = 0 ∨ e = 2 then i else i + j)

@[simp, grind =]
theorem chshDetPsi_app_edge (i j : ZMod 2) (e : ZMod 4) :
    (chshDetPsi i j).app (op ⦋1⦌) (chshEdge e) =
      if e = 0 ∨ e = 2 then deltaZMod1 i (i + j) else deltaZMod1 (i + j) i := by
  rw [chshDetPsi, chshDeltaHomEquiv_symm_app_edge]
  rcases zmod4_cases e with rfl | rfl | rfl | rfl
  · simp only [zero_add, true_or, ↓reduceIte, zmod4_ne_10, zmod4_ne_12, or_self]
  · simp only [show (1 : ZMod 4) + 1 = 2 by decide, zmod4_ne_10, zmod4_ne_12, or_self,
      ↓reduceIte, or_true]
  · simp only [show (2 : ZMod 4) + 1 = 3 by decide, or_true, ↓reduceIte, zmod4_ne_30,
      zmod4_ne_32, or_self]
  · simp only [show (3 : ZMod 4) + 1 = 0 by decide, zmod4_ne_30, zmod4_ne_32, or_self,
      ↓reduceIte, true_or]

theorem chshDetPsi_app_edges (i j : ZMod 2) :
    (chshDetPsi i j).app (op ⦋1⦌) chshσ₁ = deltaZMod1 i (i + j) ∧
      (chshDetPsi i j).app (op ⦋1⦌) chshσ₂ = deltaZMod1 (i + j) i ∧
      (chshDetPsi i j).app (op ⦋1⦌) chshσ₃ = deltaZMod1 i (i + j) ∧
      (chshDetPsi i j).app (op ⦋1⦌) chshσ₄ = deltaZMod1 (i + j) i := by
  rw [chshσ₁_def, chshσ₂_def, chshσ₃_def, chshσ₄_def]
  simp only [chshDetPsi_app_edge, true_or, or_true, zmod4_ne_10, zmod4_ne_12, zmod4_ne_30,
    zmod4_ne_32, or_self, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Row averages $p^j = \frac{1}{2} \delta^{\psi^{0,j}} + \frac{1}{2} \delta^{\psi^{1,j}}$ on
the CHSH scenario $(C_4, \Delta_{\mathbb{Z}_2})$. -/
noncomputable def chshDetRow (j : ZMod 2) : sDist chshSSet (deltaZMod 2) :=
  detAvgRow 2 (fun i j ↦ detDist (chshDetPsi i j)) j

theorem chshDetRow_def (j : ZMod 2) :
    chshDetRow j = detAvgRow 2 (fun i j ↦ detDist (chshDetPsi i j)) j := by
  rfl

/-- Explicit edge distribution formula: $p^0_{\sigma_k} = p_+$ and $p^1_{\sigma_k} = p_-$ for
every edge $\sigma_k$ ($k \in \mathbb{Z}_4$). -/
@[simp, grind =]
theorem chshDetRow_app_edge (j : ZMod 2) (e : ZMod 4) :
    (chshDetRow j).app (op ⦋1⦌) (chshEdge e) = if j = 0 then pPlus else pMinus := by
  ext y
  rw [← sDist.prob_def, chshDetRow_def, detAvgRow_def, sDist.prob_iConvexComb,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod2_eq_zero_or_one i
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [uniformStdSimplex_weights_apply, ZMod.card, Nat.cast_ofNat, detDist_prob,
    chshDetPsi_app_edge]
  rw [deltaZMod1_eta y]
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;>
    rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
    rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
    simp [h0, h1, deltaZMod1_eq_iff, pPlus_weights, pMinus_weights, zmod2_one_add_one,
      zmod4_ne_10, zmod4_ne_12, zmod4_ne_30, zmod4_ne_32]

private lemma chshDetRow_prob_edge_ne_zero (j : ZMod 2) (e : ZMod 4) (a b : ZMod 2)
    (hne : b ≠ a + j) :
    (chshDetRow j).prob (chshEdge e) (deltaZMod1 a b) = 0 := by
  rw [sDist.prob_def, chshDetRow_app_edge]
  rcases zmod2_eq_zero_or_one j with rfl | rfl
  · simp only [↓reduceIte, pPlus_weights]
    have hsum : a + b ≠ 0 := by
      intro h
      apply hne
      rw [add_zero]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> revert h <;> decide
    exact ite_eq_right_iff.2 fun h ↦ absurd h hsum
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, pMinus_weights]
    have hsum : a + b ≠ 1 := by
      intro h
      apply hne
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> revert h <;> decide
    exact ite_eq_right_iff.2 fun h ↦ absurd h hsum

/-- Vertex support of each row average: $\mathrm{Vsupp}(p^j) =
\{\delta^{\psi^{0,j}}, \delta^{\psi^{1,j}}\}$. -/
theorem vsupp_chshDetRow (j : ZMod 2) :
    Vsupp (chshDetRow j) = Set.range (fun i : ZMod 2 ↦ detDist (chshDetPsi i j)) := by
  ext q
  rw [mem_vsupp_iff]
  constructor
  · rintro ⟨hqv, hqle⟩
    have hzero : ∀ (e : ZMod 4) (a b : ZMod 2), b ≠ a + j →
        q.prob (chshEdge e) (deltaZMod1 a b) = 0 := fun e a b hne ↦ by
      by_contra hq0
      have hne0 := (supportLe_iff _ _).1 hqle 1 (chshEdge e) (deltaZMod1 a b)
        (by rwa [← sDist.prob_def])
      rw [← sDist.prob_def, chshDetRow_prob_edge_ne_zero j e a b hne] at hne0
      exact hne0 rfl
    have he0_01 : q.prob (chshEdge 0) (deltaZMod1 0 (0 + j)) =
        q.prob (chshVertex 0) (deltaZMod0 0) := by
      have hm := chsh_prob_δ_one q 0 0
      rw [chshEdge_δ_one] at hm
      rcases zmod2_eq_zero_or_one j with rfl | rfl
      · rw [hzero 0 0 1 (by decide), add_zero] at hm; simp [hm]
      · rw [hzero 0 0 0 (by decide), zero_add] at hm; simp [hm]
    have he_same : ∀ e : ZMod 4,
        (if e = 0 ∨ e = 2 then q.prob (chshEdge e) (deltaZMod1 0 j)
          else q.prob (chshEdge e) (deltaZMod1 j 0)) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
      have hv0 : q.prob (chshVertex 0) (deltaZMod0 0) =
          q.prob (chshEdge 0) (deltaZMod1 0 j) := by
        simpa [zero_add] using he0_01.symm
      have hv1 : q.prob (chshVertex 1) (deltaZMod0 j) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
        have hm := chsh_prob_δ_zero q 0 j
        rw [chshEdge_δ_zero, zero_add] at hm
        have hj1 : j ≠ 1 + j := by rcases zmod2_eq_zero_or_one j with rfl | rfl <;> decide
        rw [hzero 0 1 j hj1, add_zero] at hm
        exact hm.trans hv0.symm
      have he1 : q.prob (chshEdge 1) (deltaZMod1 j 0) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
        have hm := chsh_prob_δ_one q 1 j
        rw [chshEdge_δ_one] at hm
        have hj1 : 1 ≠ j + j := by rcases zmod2_eq_zero_or_one j with rfl | rfl <;> decide
        rw [hzero 1 j 1 hj1, add_zero] at hm
        exact hm.symm.trans hv1
      have hv2 : q.prob (chshVertex 2) (deltaZMod0 0) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
        have hm := chsh_prob_δ_zero q 1 0
        rw [chshEdge_δ_zero, show (1 : ZMod 4) + 1 = 2 by decide] at hm
        have h1j : (0 : ZMod 2) ≠ (1 + j) + j := by
          rcases zmod2_eq_zero_or_one j with rfl | rfl <;> decide
        rcases zmod2_eq_zero_or_one j with rfl | rfl
        · rw [hzero 1 1 0 h1j, add_zero] at hm; exact hm.trans he1
        · rw [hzero 1 0 0 h1j, zero_add] at hm; exact hm.trans he1
      have he2 : q.prob (chshEdge 2) (deltaZMod1 0 j) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
        have hm := chsh_prob_δ_one q 2 0
        rw [chshEdge_δ_one] at hm
        rcases zmod2_eq_zero_or_one j with rfl | rfl
        · rw [hzero 2 0 1 (by decide), add_zero] at hm; exact hm.symm.trans hv2
        · rw [hzero 2 0 0 (by decide), zero_add] at hm; exact hm.symm.trans hv2
      have hv3 : q.prob (chshVertex 3) (deltaZMod0 j) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
        have hm := chsh_prob_δ_zero q 2 j
        rw [chshEdge_δ_zero, show (2 : ZMod 4) + 1 = 3 by decide] at hm
        have hj1 : j ≠ 1 + j := by rcases zmod2_eq_zero_or_one j with rfl | rfl <;> decide
        rw [hzero 2 1 j hj1, add_zero] at hm
        exact hm.trans he2
      have he3 : q.prob (chshEdge 3) (deltaZMod1 j 0) =
          q.prob (chshVertex 0) (deltaZMod0 0) := by
        have hm := chsh_prob_δ_one q 3 j
        rw [chshEdge_δ_one] at hm
        have hj1 : 1 ≠ j + j := by rcases zmod2_eq_zero_or_one j with rfl | rfl <;> decide
        rw [hzero 3 j 1 hj1, add_zero] at hm
        exact hm.symm.trans hv3
      intro e
      rcases zmod4_cases e with rfl | rfl | rfl | rfl
      · simp [hv0]
      · simp [he1, show ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) by decide]
      · simp [he2]
      · simp [he3, show ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) by decide]
    let t : ℝ := q.prob (chshVertex 0) (deltaZMod0 0)
    have ht_nonneg : 0 ≤ t := q.prob_nonneg _ _
    have ht_le_one : t ≤ 1 := q.prob_le_one _ _
    have hq_comb : q = convexCombPair t (1 - t) ht_nonneg (sub_nonneg.2 ht_le_one)
        (add_sub_cancel _ _) (detDist (chshDetPsi 0 j)) (detDist (chshDetPsi 1 j)) := by
      apply sDist_chsh_ext_edge
      intro e
      ext y
      rw [← sDist.prob_def, ← sDist.prob_def, sDist.prob_convexCombPair, detDist_prob,
        detDist_prob, chshDetPsi_app_edge, chshDetPsi_app_edge]
      rw [deltaZMod1_eta y]
      have he := he_same e
      have htot := chsh_edge_prob_sum q e
      rcases zmod2_eq_zero_or_one j with rfl | rfl
      · have h01 := hzero e 0 1 (by decide)
        have h10 := hzero e 1 0 (by decide)
        rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
          rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
          rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
          simp [t, h0, h1, deltaZMod1_eq_iff, zmod4_ne_10, zmod4_ne_12, zmod4_ne_30, zmod4_ne_32]
            at he ⊢ <;>
          linarith
      · have h00 := hzero e 0 0 (by decide)
        have h11 := hzero e 1 1 (by decide)
        rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
          rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
          rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
          simp [t, h0, h1, deltaZMod1_eq_iff, zmod4_ne_10, zmod4_ne_12, zmod4_ne_30, zmod4_ne_32,
            zmod2_one_add_one] at he ⊢ <;>
          linarith
    by_cases ht0 : t = 0
    · refine ⟨1, ?_⟩
      apply sDist.ext_prob
      intro n x y
      rw [hq_comb, sDist.prob_convexCombPair, ht0]
      ring
    · by_cases ht1 : t = 1
      · refine ⟨0, ?_⟩
        apply sDist.ext_prob
        intro n x y
        rw [hq_comb, sDist.prob_convexCombPair, ht1]
        ring
      · have ht0_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
        have ht1_lt : t < 1 := lt_of_le_of_ne ht_le_one ht1
        have hdet_eq := (isVertex_iff q).1 hqv _ _ t ht0_pos ht1_lt hq_comb
        have h00 := congrArg (fun d : sDist chshSSet (deltaZMod 2) ↦
          d.prob (chshVertex 0) (deltaZMod0 0)) hdet_eq
        rw [← chshEdge_δ_one 0, sDist.prob_def, sDist.prob_def, sDist.app_δ, sDist.app_δ,
          detDist_app, detDist_app, StdSimplex.map_single, StdSimplex.map_single,
          chshDetPsi_app_edge, chshDetPsi_app_edge,
          ite_eq_left_iff.2 (fun hn ↦ absurd (Or.inl rfl) hn),
          ite_eq_left_iff.2 (fun hn ↦ absurd (Or.inl rfl) hn),
          deltaZMod1_δ_one, deltaZMod1_δ_one,
          StdSimplex.weights_single, StdSimplex.weights_single] at h00
        have h0ne1 : (deltaZMod0 (0 : ZMod 2)) ≠ deltaZMod0 (1 : ZMod 2) := fun h ↦
          absurd (deltaZMod0_eq_iff.1 h) (by decide)
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h0ne1] at h00
        norm_num at h00
  · rintro ⟨i, rfl⟩
    refine ⟨isVertex_detDist _, ?_⟩
    rw [supportLe_iff]
    intro n x y hne
    rw [detDist_app, StdSimplex.weights_single] at hne
    have hy : y = (chshDetPsi i j).app (op ⦋n⦌) x := by
      by_contra hny
      exact hne (Finsupp.single_eq_of_ne hny)
    subst hy
    rw [chshDetRow_def, detAvgRow_def, sDist.weights_iConvexComb_app,
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    have hpos : 0 < (uniformStdSimplex (ZMod 2)).weights i *
        ((detDist (chshDetPsi i j)).app (op ⦋n⦌) x).weights
          ((chshDetPsi i j).app (op ⦋n⦌) x) := by
      rw [uniformStdSimplex_weights_apply, ZMod.card, detDist_app,
        StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]
      norm_num
    have hle : (uniformStdSimplex (ZMod 2)).weights i *
          ((detDist (chshDetPsi i j)).app (op ⦋n⦌) x).weights
            ((chshDetPsi i j).app (op ⦋n⦌) x) ≤
        ∑ i' : ZMod 2, (uniformStdSimplex (ZMod 2)).weights i' *
          ((detDist (chshDetPsi i' j)).app (op ⦋n⦌) x).weights
            ((chshDetPsi i j).app (op ⦋n⦌) x) :=
      Finset.single_le_sum
        (fun i' _ ↦ mul_nonneg ((uniformStdSimplex (ZMod 2)).weights_nonneg i')
          (((detDist (chshDetPsi i' j)).app (op ⦋n⦌) x).weights_nonneg _))
        (Finset.mem_univ i)
    exact (lt_of_lt_of_le hpos hle).ne'

/-- Each slice $\{\delta^{\psi^{0,j}}, \delta^{\psi^{1,j}}\}$ ($j \in \mathbb{Z}_2$) on the
CHSH scenario is a closed set of vertices. -/
theorem isClosedVertexSet_chshDetPsi (j : ZMod 2) :
    IsClosedVertexSet (fun i : ZMod 2 ↦ detDist (chshDetPsi i j)) := by
  have hv := vsupp_chshDetRow j
  rw [chshDetRow_def, detAvgRow_def] at hv
  exact (isClosedVertexSet_iff_vsupp_uniform _ (fun _ ↦ isVertex_detDist _)).2 hv

/-- Restricting `chshDetPsi` along $L^{(3)} \hookrightarrow C_4$ gives a complete collection
with witness matrices $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$,
$B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, and $h = 1$. -/
theorem isCompleteDetCollectionWith_chshDetPsi :
    IsCompleteDetCollectionWith 2 (fun i j ↦ chshLine3Incl ≫ chshDetPsi i j)
      !![1, 1; 1, 0] !![1, 0; 1, 1] 1 := by
  have heval : ∀ (i j : ZMod 2) (r : Fin 3),
      (chshLine3Incl ≫ chshDetPsi i j).app (op ⦋1⦌) (lineEdge 3 r) =
        if r = 1 then deltaZMod1 (i + j) i else deltaZMod1 i (i + j) := fun i j r ↦ by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, chshLine3Incl_edge, chshDetPsi_app_edge]
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, true_or, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide]
    · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one, zmod4_ne_10, zmod4_ne_12,
        or_self, ↓reduceIte]
    · simp only [Fin.reduceFinMk, Fin.isValue, Nat.cast_ofNat, or_true, ↓reduceIte,
        show (2 : Fin 3) ≠ 1 by decide]
  have hA00 : (!![(1 : ZMod 2), 1; 1, 0]) 0 0 = 1 := rfl
  have hA01 : (!![(1 : ZMod 2), 1; 1, 0]) 0 1 = 1 := rfl
  have hA10 : (!![(1 : ZMod 2), 1; 1, 0]) 1 0 = 1 := rfl
  have hA11 : (!![(1 : ZMod 2), 1; 1, 0]) 1 1 = 0 := rfl
  have hB00 : (!![(1 : ZMod 2), 0; 1, 1]) 0 0 = 1 := rfl
  have hB01 : (!![(1 : ZMod 2), 0; 1, 1]) 0 1 = 0 := rfl
  have hB10 : (!![(1 : ZMod 2), 0; 1, 1]) 1 0 = 1 := rfl
  have hB11 : (!![(1 : ZMod 2), 0; 1, 1]) 1 1 = 1 := rfl
  rw [isCompleteDetCollectionWith_iff]
  refine ⟨fun y ↦ ⟨y 0, y 1 - y 0, ?_⟩, fun i j ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [heval, ite_eq_right (by decide)]
    have hadd : y 0 + (y 1 - y 0) = y 1 := by ring
    rw [hadd]
    exact (deltaZMod1_eta y).symm
  · rw [heval, ite_eq_left rfl, hA00, hA01, hA10, hA11]
    congr 1 <;> ring
  · rw [heval, ite_eq_right (by decide), hB00, hB01, hB10, hB11]
    congr 1 <;> ring
  · rw [hA00, hA01, hA10, hA11]; decide
  · rw [hB00, hB01, hB10, hB11]; decide
  · rw [hA00, hA01, hB00, hB01, hB10, hB11]; decide

/-- The simplicial map $\psi \in \mathbf{sSet}(C_4, \Delta_{\mathbb{Z}_2})$ on the CHSH scenario
with $\psi_{\sigma_1} = (0,0)$, $\psi_{\sigma_2} = (0,1)$, $\psi_{\sigma_3} = (1,1)$, and
$\psi_{\sigma_4} = (1,0)$. -/
def chshDetActPsi : chshSSet ⟶ deltaZMod 2 :=
  (chshDeltaHomEquiv 2).symm (fun e : ZMod 4 ↦ if e.val < 2 then 0 else 1)

theorem chshDetActPsi_app_edges :
    chshDetActPsi.app (op ⦋1⦌) chshσ₁ = deltaZMod1 0 0 ∧
      chshDetActPsi.app (op ⦋1⦌) chshσ₂ = deltaZMod1 0 1 ∧
      chshDetActPsi.app (op ⦋1⦌) chshσ₃ = deltaZMod1 1 1 ∧
      chshDetActPsi.app (op ⦋1⦌) chshσ₄ = deltaZMod1 1 0 := by
  rw [chshσ₁_def, chshσ₂_def, chshσ₃_def, chshσ₄_def]
  simp only [chshDetActPsi, chshDeltaHomEquiv_symm_app_edge]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Restricting `chshDetActPsi` along $L^{(3)} \hookrightarrow C_4$ recovers `psiH 2 1`. -/
theorem chshLine3Incl_comp_chshDetActPsi :
    chshLine3Incl ≫ chshDetActPsi = psiH 2 1 := by
  apply (lineDeltaHomEquiv 3 2).injective
  ext v
  rw [psiH_def, Equiv.apply_symm_apply, lineDeltaHomEquiv_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, chshLine3Incl_vertex,
    ← chshDeltaHomEquiv_apply 2 chshDetActPsi (v.val : ZMod 4),
    chshDetActPsi, Equiv.apply_symm_apply]
  fin_cases v <;> decide

/-- On every edge $\sigma_k$ of $C_4$, the $4$-element average
$\frac{1}{4} \sum_{i,j \in \mathbb{Z}_2} \delta^{\psi^{i,j}}$ is the uniform distribution on
$(\Delta_{\mathbb{Z}_2})_1$. -/
theorem chshDetMix_app_edge_eq_uniform (e : ZMod 4) :
    (iConvexComb (uniformStdSimplex (ZMod 2 × ZMod 2))
        (fun p ↦ detDist (chshDetPsi p.1 p.2))).app (op ⦋1⦌) (chshEdge e) =
      uniformStdSimplex ((deltaZMod 2) _⦋1⦌) := by
  ext y
  rw [← sDist.prob_def, sDist.prob_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod2_eq_zero_or_one i
  rw [huniv]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), uniformStdSimplex_weights_apply,
    Fintype.card_prod, ZMod.card, detDist_prob, chshDetPsi_app_edge]
  have hcard : Fintype.card ((deltaZMod 2) _⦋1⦌) = 4 := by
    change Fintype.card (Fin 2 → ZMod 2) = 4
    simp
  rw [hcard, deltaZMod1_eta y]
  rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
    rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
    simp [h0, h1, deltaZMod1_eq_iff, zmod2_one_add_one,
      zmod4_ne_10, zmod4_ne_12, zmod4_ne_30, zmod4_ne_32]

/-- On every edge $\sigma_k$ of $C_4$, $\psi \cdot \frac{1}{4} \sum_{i,j} \delta^{\psi^{i,j}}$
is also uniform. -/
theorem sMapAct_chshDetMix_app_edge_eq_uniform (e : ZMod 4) :
    (sMapAct chshDetActPsi
        (iConvexComb (uniformStdSimplex (ZMod 2 × ZMod 2))
          (fun p ↦ detDist (chshDetPsi p.1 p.2)))).app (op ⦋1⦌) (chshEdge e) =
      uniformStdSimplex ((deltaZMod 2) _⦋1⦌) := by
  ext y
  rw [← sDist.prob_def, sMapAct_prob, sDist.prob_def, chshDetMix_app_edge_eq_uniform e,
    uniformStdSimplex_weights_apply, uniformStdSimplex_weights_apply]

/-- Balance condition for the CHSH deterministic-vertex family:
$\frac{1}{4} \sum_{i,j} \delta^{\psi^{i,j}} =
\psi \cdot \frac{1}{4} \sum_{i,j} \delta^{\psi^{i,j}}$. -/
theorem chshDetMix_eq_sMapAct :
    iConvexComb (uniformStdSimplex (ZMod 2 × ZMod 2)) (fun p ↦ detDist (chshDetPsi p.1 p.2)) =
      sMapAct chshDetActPsi
        (iConvexComb (uniformStdSimplex (ZMod 2 × ZMod 2))
          (fun p ↦ detDist (chshDetPsi p.1 p.2))) := by
  apply sDist_chsh_ext_edge
  intro e
  rw [chshDetMix_app_edge_eq_uniform e, sMapAct_chshDetMix_app_edge_eq_uniform e]

/-- Contextual vertex in $\mathrm{sDist}(\Sigma C_4, \Delta_{\mathbb{Z}_2})$ on the suspended
CHSH scenario, matching the extremal box of Barrett et al. -/
noncomputable def chshBarrettEq27 : sDist (suspSSet chshSSet) (deltaZMod 2) :=
  suspDetVertex isConnectedSSet_chshSSet (fun i j ↦ detDist (chshDetPsi i j)) chshDetActPsi
    chshDetMix_eq_sMapAct

theorem chshBarrettEq27_def :
    chshBarrettEq27 =
      suspDetVertex isConnectedSSet_chshSSet (fun i j ↦ detDist (chshDetPsi i j)) chshDetActPsi
        chshDetMix_eq_sMapAct := by
  rfl

/-- `chshBarrettEq27` is a vertex of $\mathrm{sDist}(\Sigma C_4, \Delta_{\mathbb{Z}_2})$. -/
theorem isVertex_chshBarrettEq27 : IsVertex chshBarrettEq27 :=
  isVertex_suspDetVertex isConnectedSSet_chshSSet isFinitelyGeneratedSSet_chshSSet
    (fun i j ↦ detDist (chshDetPsi i j)) isClosedVertexSet_chshDetPsi chshLine3Incl
    (fun i j ↦ chshLine3Incl ≫ chshDetPsi i j) !![1, 1; 1, 0] !![1, 0; 1, 1] 1
    (fun i j ↦ pullbackMeas_detDist chshLine3Incl (chshDetPsi i j))
    isCompleteDetCollectionWith_chshDetPsi chshDetActPsi chshLine3Incl_comp_chshDetActPsi
    chshDetMix_eq_sMapAct

/-- `chshBarrettEq27` is contextual on $(\Sigma C_4, \Delta_{\mathbb{Z}_2})$. -/
theorem isContextual_chshBarrettEq27 : IsContextual chshBarrettEq27 :=
  isContextual_suspDetVertex isConnectedSSet_chshSSet isFinitelyGeneratedSSet_chshSSet (by decide)
    (fun i j ↦ detDist (chshDetPsi i j)) isClosedVertexSet_chshDetPsi chshLine3Incl
    (fun i j ↦ chshLine3Incl ≫ chshDetPsi i j) !![1, 1; 1, 0] !![1, 0; 1, 1] 1
    (fun i j ↦ pullbackMeas_detDist chshLine3Incl (chshDetPsi i j))
    isCompleteDetCollectionWith_chshDetPsi chshDetActPsi chshLine3Incl_comp_chshDetActPsi
    chshDetMix_eq_sMapAct

/-- The suspended CHSH distribution `chshBarrettEq27` is a contextual vertex. -/
theorem isContextual_and_isVertex_chshBarrettEq27 :
    IsContextual chshBarrettEq27 ∧ IsVertex chshBarrettEq27 :=
  ⟨isContextual_chshBarrettEq27, isVertex_chshBarrettEq27⟩

/-! ### 2. General $\Sigma L^{(3)}$ Example -/

/-- For any complete collection $\{\varphi^{i,j}\}$ on $(L^{(3)}, \Delta_{\mathbb{Z}_m})$, the
$m^2$-average $\frac{1}{m^2}\sum_{i,j} \delta^{\varphi^{i,j}}$ is uniform on each edge $\sigma_r$.
-/
theorem iConvexComb_detDist_app_edge_eq_uniform {m : ℕ} [NeZero m]
    {φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m)}
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h) (r : Fin 3) :
    (iConvexComb (uniformStdSimplex (ZMod m × ZMod m))
        (fun p ↦ detDist (φ p.1 p.2))).app (op ⦋1⦌) (lineEdge 3 r) =
      uniformStdSimplex ((deltaZMod m) _⦋1⦌) := by
  classical
  let e := Equiv.ofBijective _ (hφ.edge_bijective r)
  ext y
  rw [← sDist.prob_def, sDist.prob_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  have hsingle : (∑ p : ZMod m × ZMod m,
      (uniformStdSimplex (ZMod m × ZMod m)).weights p *
        (detDist (φ p.1 p.2)).prob (lineEdge 3 r) y) =
      (uniformStdSimplex (ZMod m × ZMod m)).weights (e.symm y) := by
    rw [Finset.sum_eq_single (e.symm y)]
    · have heq : (φ (e.symm y).1 (e.symm y).2).app (op ⦋1⦌) (lineEdge 3 r) = y :=
        e.apply_symm_apply y
      rw [detDist_prob, ite_eq_left_iff.2 (fun hne ↦ absurd heq hne), mul_one]
    · intro p _ hp
      have hne : (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 r) ≠ y := fun hpeq ↦
        hp (e.injective (hpeq.trans (e.apply_symm_apply y).symm))
      rw [detDist_prob, ite_eq_right_iff.2 (fun hpeq ↦ absurd hpeq hne), mul_zero]
    · intro hnu; exact absurd (Finset.mem_univ _) hnu
  rw [hsingle, uniformStdSimplex_weights_apply, uniformStdSimplex_weights_apply,
    Fintype.card_prod, ZMod.card]
  congr 2
  change m * m = Fintype.card (Fin 2 → ZMod m)
  simp [Fintype.card_pi, ZMod.card, sq]

/-- Balance identity for any complete collection on $L^{(3)}$:
$\frac{1}{m^2}\sum_{i,j} \delta^{\varphi^{i,j}} = \psi^h \cdot
\left(\frac{1}{m^2}\sum_{i,j} \delta^{\varphi^{i,j}}\right)$. -/
theorem iConvexComb_detDist_eq_sMapAct_psiH {m : ℕ} [NeZero m]
    {φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m)}
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h) :
    iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ detDist (φ p.1 p.2)) =
      sMapAct (psiH m h)
        (iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ detDist (φ p.1 p.2))) := by
  apply sDist_line_ext_edge
  intro r
  have hunif := iConvexComb_detDist_app_edge_eq_uniform hφ r
  rw [hunif]
  ext y
  rw [← sDist.prob_def, sMapAct_prob, sDist.prob_def, hunif,
    uniformStdSimplex_weights_apply, uniformStdSimplex_weights_apply]

/-- Suspension distribution in $\mathrm{sDist}(\Sigma L^{(3)}, \Delta_{\mathbb{Z}_m})$ built from
a complete collection $\{\varphi^{i,j}\}$ of deterministic distributions on $L^{(3)}$. -/
noncomputable def suspLine3DetVertex {m : ℕ} [NeZero m]
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h) :
    sDist (suspSSet (lineSSet 3)) (deltaZMod m) :=
  suspDetVertex (isConnectedSSet_lineSSet 3) (fun i j ↦ detDist (φ i j)) (psiH m h)
    (iConvexComb_detDist_eq_sMapAct_psiH hφ)

/-- When each slice $\{\delta^{\varphi^{i,j}}\}_i$ is a closed set of vertices,
`suspLine3DetVertex φ hφ` is a vertex of $\mathrm{sDist}(\Sigma L^{(3)}, \Delta_{\mathbb{Z}_m})$. -/
theorem isVertex_suspLine3DetVertex {m : ℕ} [NeZero m]
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h)
    (hclosed : ∀ j : ZMod m, IsClosedVertexSet (fun i : ZMod m ↦ detDist (φ i j))) :
    IsVertex (suspLine3DetVertex φ hφ) :=
  isVertex_suspDetVertex (isConnectedSSet_lineSSet 3) (isFinitelyGeneratedSSet_lineSSet 3)
    (fun i j ↦ detDist (φ i j)) hclosed (𝟙 (lineSSet 3)) φ A B h
    (fun i j ↦ by rw [pullbackMeas_detDist, Category.id_comp]) hφ (psiH m h)
    (Category.id_comp _) (iConvexComb_detDist_eq_sMapAct_psiH hφ)

/-- For $m \ge 2$ and closed row slices, `suspLine3DetVertex φ hφ` is a contextual vertex of
$\mathrm{sDist}(\Sigma L^{(3)}, \Delta_{\mathbb{Z}_m})$. -/
theorem isContextual_suspLine3DetVertex {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h)
    (hclosed : ∀ j : ZMod m, IsClosedVertexSet (fun i : ZMod m ↦ detDist (φ i j))) :
    IsContextual (suspLine3DetVertex φ hφ) :=
  isContextual_suspDetVertex (isConnectedSSet_lineSSet 3) (isFinitelyGeneratedSSet_lineSSet 3) hm
    (fun i j ↦ detDist (φ i j)) hclosed (𝟙 (lineSSet 3)) φ A B h
    (fun i j ↦ by rw [pullbackMeas_detDist, Category.id_comp]) hφ (psiH m h)
    (Category.id_comp _) (iConvexComb_detDist_eq_sMapAct_psiH hφ)

/-- Combined contextual-vertex statement for `suspLine3DetVertex` on
$(\Sigma L^{(3)}, \Delta_{\mathbb{Z}_m})$. -/
theorem isContextual_and_isVertex_suspLine3DetVertex {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h)
    (hclosed : ∀ j : ZMod m, IsClosedVertexSet (fun i : ZMod m ↦ detDist (φ i j))) :
    IsContextual (suspLine3DetVertex φ hφ) ∧ IsVertex (suspLine3DetVertex φ hφ) :=
  ⟨isContextual_suspLine3DetVertex hm φ hφ hclosed,
   isVertex_suspLine3DetVertex φ hφ hclosed⟩

/-! ### 3. Section 5.2 Closedness Remark and Non-Closed Counterexample -/

private lemma compDetCollectionExam_app_edge (m : ℕ) (i j : ZMod m) (r : Fin 3) :
    (compDetCollectionExam m i j).app (op ⦋1⦌) (lineEdge 3 r) =
      deltaZMod1 (i + (r.val : ZMod m) * j) (i + ((r.val : ZMod m) + 1) * j) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  rcases hr with rfl | rfl | rfl
  · simp [compDetCollectionExam_edge_zero]
  · rw [compDetCollectionExam_edge_one]
    have h1 : ((1 : Fin 3).val : ZMod m) = 1 := by
      rw [show (1 : Fin 3).val = 1 from rfl, Nat.cast_one]
    rw [h1]
    refine congr_arg₂ deltaZMod1 (by ring) (by ring)
  · rw [compDetCollectionExam_edge_two]
    have h2 : ((2 : Fin 3).val : ZMod m) = 2 := by
      rw [show (2 : Fin 3).val = 2 from rfl, Nat.cast_ofNat]
    rw [h2]
    refine congr_arg₂ deltaZMod1 rfl (by ring)

/-- For every `m ≠ 0` and `j : ZMod m`, the row slice
`{detDist (compDetCollectionExam m i j) : i ∈ ZMod m}` is a closed set of vertices. -/
theorem isClosedVertexSet_compDetCollectionExam (m : ℕ) [NeZero m] (j : ZMod m) :
    IsClosedVertexSet (fun i : ZMod m ↦ detDist (compDetCollectionExam m i j)) := by
  classical
  rw [isClosedVertexSet_iff]
  refine ⟨fun _ ↦ isVertex_detDist _, fun w q hq ↦ ?_⟩
  rw [mem_vsupp_iff] at hq
  rcases hq with ⟨hqv, hqle⟩
  have hzero : ∀ (r : Fin 3) (a b : ZMod m), b ≠ a + j →
      q.prob (lineEdge 3 r) (deltaZMod1 a b) = 0 := fun r a b hne ↦ by
    by_contra hq0
    have hne0 := (supportLe_iff _ _).1 hqle 1 (lineEdge 3 r) (deltaZMod1 a b)
      (by rwa [← sDist.prob_def])
    rw [sDist.weights_iConvexComb_app, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hne0
    have h0 : ∑ i : ZMod m, w.weights i *
        ((detDist (compDetCollectionExam m i j)).app (op ⦋1⦌) (lineEdge 3 r)).weights
          (deltaZMod1 a b) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← sDist.prob_def, detDist_prob, compDetCollectionExam_app_edge]
      have hne_pair : deltaZMod1 (i + (r.val : ZMod m) * j) (i + ((r.val : ZMod m) + 1) * j) ≠
          deltaZMod1 a b := by
        intro heq
        obtain ⟨h1, h2⟩ := deltaZMod1_eq_iff.1 heq
        apply hne
        calc b = i + ((r.val : ZMod m) + 1) * j := h2.symm
          _ = (i + (r.val : ZMod m) * j) + j := by ring
          _ = a + j := by rw [h1]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hne_pair, mul_zero]
    exact hne0 h0
  have hedge_v : ∀ (r : Fin 3) (a : ZMod m),
      q.prob (lineEdge 3 r) (deltaZMod1 a (a + j)) =
        q.prob (lineVertex 3 r.castSucc) (deltaZMod0 a) := fun r a ↦ by
    rw [line_prob_δ_one q r a, Finset.sum_eq_single (a + j)]
    · intro b _ hb
      exact hzero r a b hb
    · intro hnu; exact absurd (Finset.mem_univ _) hnu
  have hv_succ : ∀ (r : Fin 3) (c : ZMod m),
      q.prob (lineVertex 3 r.succ) (deltaZMod0 c) =
        q.prob (lineVertex 3 r.castSucc) (deltaZMod0 (c - j)) := fun r c ↦ by
    rw [line_prob_δ_zero q r c, Finset.sum_eq_single (c - j)]
    · have h1 := hedge_v r (c - j)
      rwa [sub_add_cancel] at h1
    · intro a _ ha
      exact hzero r a c (fun hc ↦ ha (eq_sub_of_add_eq hc.symm))
    · intro hnu; exact absurd (Finset.mem_univ _) hnu
  have hv_all : ∀ (v : Fin 4) (c : ZMod m),
      q.prob (lineVertex 3 v) (deltaZMod0 c) =
        q.prob (lineVertex 3 0) (deltaZMod0 (c - (v.val : ZMod m) * j)) := fun v c ↦ by
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl
    · simp
    · simpa [Fin.val_one] using hv_succ 0 c
    · have h1 := hv_succ 1 c
      have h0 := hv_succ 0 (c - j)
      have hv2 : q.prob (lineVertex 3 2) (deltaZMod0 c) =
          q.prob (lineVertex 3 0) (deltaZMod0 (c - j - j)) := h1.trans h0
      rw [hv2]
      congr 2; simp only [Fin.val_two, Nat.cast_ofNat]; ring
    · have h2 := hv_succ 2 c
      have h1 := hv_succ 1 (c - j)
      have h0 := hv_succ 0 (c - j - j)
      have hv3 : q.prob (lineVertex 3 3) (deltaZMod0 c) =
          q.prob (lineVertex 3 0) (deltaZMod0 (c - j - j - j)) := h2.trans (h1.trans h0)
      rw [hv3]
      congr 2
      have h3 : (3 : Fin 4).val = 3 := rfl
      rw [h3, Nat.cast_ofNat]
      ring
  let wv : StdSimplex ℝ (ZMod m) :=
    { weights := Finsupp.onFinset Finset.univ
        (fun i ↦ q.prob (lineVertex 3 0) (deltaZMod0 i)) (fun _ _ ↦ Finset.mem_univ _)
      nonneg := fun i ↦ q.prob_nonneg _ _
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.onFinset_apply, sDist.prob_def]
        have htot := (q.app (op ⦋0⦌) (lineVertex 3 0)).total_of_fintype
        rw [← htot]
        refine Finset.sum_nbij deltaZMod0 (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ deltaZMod0_eq_iff.1 h)
          (fun y _ ↦ ⟨y 0, Finset.mem_univ _, (deltaZMod0_eta y).symm⟩)
          (fun _ _ ↦ rfl) }
  have hq_comb : q = iConvexComb wv (fun i ↦ detDist (compDetCollectionExam m i j)) := by
    apply sDist_line_ext_edge
    intro r
    ext y
    rw [← sDist.prob_def, ← sDist.prob_def, sDist.prob_iConvexComb,
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    rw [deltaZMod1_eta y]
    have hsum_rhs : (∑ i : ZMod m, wv.weights i *
        (detDist (compDetCollectionExam m i j)).prob (lineEdge 3 r)
          (deltaZMod1 (y 0) (y 1))) =
        if y 1 = y 0 + j then wv.weights (y 0 - (r.val : ZMod m) * j) else 0 := by
      by_cases hy : y 1 = y 0 + j
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hy h)]
        rw [Finset.sum_eq_single (y 0 - (r.val : ZMod m) * j)]
        · rw [detDist_prob, compDetCollectionExam_app_edge]
          have heq : deltaZMod1 (y 0 - (r.val : ZMod m) * j + (r.val : ZMod m) * j)
              (y 0 - (r.val : ZMod m) * j + ((r.val : ZMod m) + 1) * j) =
              deltaZMod1 (y 0) (y 1) := by
            rw [hy]; congr 1 <;> ring
          rw [ite_eq_left_iff.2 (fun h ↦ absurd heq h), mul_one]
        · intro i _ hi
          rw [detDist_prob, compDetCollectionExam_app_edge]
          have hne : deltaZMod1 (i + (r.val : ZMod m) * j) (i + ((r.val : ZMod m) + 1) * j) ≠
              deltaZMod1 (y 0) (y 1) := fun heq ↦
            hi (eq_sub_of_add_eq (deltaZMod1_eq_iff.1 heq).1)
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, mul_zero]
        · intro hnu; exact absurd (Finset.mem_univ _) hnu
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hy)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [detDist_prob, compDetCollectionExam_app_edge]
        have hne : deltaZMod1 (i + (r.val : ZMod m) * j) (i + ((r.val : ZMod m) + 1) * j) ≠
            deltaZMod1 (y 0) (y 1) := fun heq ↦ by
          obtain ⟨h1, h2⟩ := deltaZMod1_eq_iff.1 heq
          apply hy
          calc y 1 = i + ((r.val : ZMod m) + 1) * j := h2.symm
            _ = (i + (r.val : ZMod m) * j) + j := by ring
            _ = y 0 + j := by rw [h1]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, mul_zero]
    rw [hsum_rhs]
    by_cases hy : y 1 = y 0 + j
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hy h), hy]
      calc q.prob (lineEdge 3 r) (deltaZMod1 (y 0) (y 0 + j))
          = q.prob (lineVertex 3 r.castSucc) (deltaZMod0 (y 0)) := hedge_v r (y 0)
        _ = q.prob (lineVertex 3 0) (deltaZMod0 (y 0 - (r.castSucc.val : ZMod m) * j)) :=
            hv_all r.castSucc (y 0)
        _ = wv.weights (y 0 - (r.val : ZMod m) * j) := by
            simp only [wv, Finsupp.onFinset_apply, Fin.val_castSucc]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hy)]
      exact hzero r (y 0) (y 1) hy
  have hnc : IsNoncontextual q := by
    rw [isNoncontextual_iff]
    refine ⟨wv.map (fun i ↦ compDetCollectionExam m i j), ?_⟩
    rw [thetaMap_def, StdSimplex.affineMapMk_apply, iConvexComb_map]
    exact hq_comb.symm
  obtain ⟨ψ, rfl⟩ := (isNoncontextual_and_isVertex_iff_exists_detDist q).1 ⟨hnc, hqv⟩
  let i₀ : ZMod m := (ψ.app (op ⦋0⦌) (lineVertex 3 0)) 0
  have hψ_edge : ∀ r : Fin 3,
      ((detDist ψ).app (op ⦋1⦌) (lineEdge 3 r)).weights
        (ψ.app (op ⦋1⦌) (lineEdge 3 r)) ≠ 0 := fun r ↦ by
    rw [detDist_app, StdSimplex.weights_single, Finsupp.single_eq_same]
    exact one_ne_zero
  have hstep : ∀ r : Fin 3,
      (ψ.app (op ⦋1⦌) (lineEdge 3 r)) 1 = (ψ.app (op ⦋1⦌) (lineEdge 3 r)) 0 + j := fun r ↦ by
    by_contra hne
    have hz : (detDist ψ).prob (lineEdge 3 r) (deltaZMod1
        ((ψ.app (op ⦋1⦌) (lineEdge 3 r)) 0) ((ψ.app (op ⦋1⦌) (lineEdge 3 r)) 1)) = 0 :=
      hzero r _ _ hne
    rw [← deltaZMod1_eta (ψ.app (op ⦋1⦌) (lineEdge 3 r)), sDist.prob_def] at hz
    exact hψ_edge r hz
  have hv_ψ : ∀ v : Fin 4, (ψ.app (op ⦋0⦌) (lineVertex 3 v)) 0 = i₀ + (v.val : ZMod m) * j := by
    have hsucc_ψ : ∀ r : Fin 3,
        (ψ.app (op ⦋0⦌) (lineVertex 3 r.succ)) 0 =
          (ψ.app (op ⦋0⦌) (lineVertex 3 r.castSucc)) 0 + j := fun r ↦ by
      have hn0 := congrFun (NatTrans.naturality_apply ψ (SimplexCategory.δ (0 : Fin 2)).op
        (lineEdge 3 r)) 0
      have hn1 := congrFun (NatTrans.naturality_apply ψ (SimplexCategory.δ (1 : Fin 2)).op
        (lineEdge 3 r)) 0
      change (ψ.app (op ⦋0⦌) ((lineSSet 3).δ 0 (lineEdge 3 r))) 0 =
        ((deltaZMod m).δ 0 (ψ.app (op ⦋1⦌) (lineEdge 3 r))) 0 at hn0
      change (ψ.app (op ⦋0⦌) ((lineSSet 3).δ 1 (lineEdge 3 r))) 0 =
        ((deltaZMod m).δ 1 (ψ.app (op ⦋1⦌) (lineEdge 3 r))) 0 at hn1
      rw [lineEdge_δ_zero] at hn0
      rw [lineEdge_δ_one] at hn1
      have h0' : (ψ.app (op ⦋0⦌) (lineVertex 3 r.succ)) 0 =
          (ψ.app (op ⦋1⦌) (lineEdge 3 r)) 1 := hn0
      have h1' : (ψ.app (op ⦋0⦌) (lineVertex 3 r.castSucc)) 0 =
          (ψ.app (op ⦋1⦌) (lineEdge 3 r)) 0 := hn1
      rw [h0', h1']
      exact hstep r
    have hstep0 : (ψ.app (op ⦋0⦌) (lineVertex 3 1)) 0 = (ψ.app (op ⦋0⦌) (lineVertex 3 0)) 0 + j :=
      hsucc_ψ 0
    have hstep1 : (ψ.app (op ⦋0⦌) (lineVertex 3 2)) 0 = (ψ.app (op ⦋0⦌) (lineVertex 3 1)) 0 + j :=
      hsucc_ψ 1
    have hstep2 : (ψ.app (op ⦋0⦌) (lineVertex 3 3)) 0 = (ψ.app (op ⦋0⦌) (lineVertex 3 2)) 0 + j :=
      hsucc_ψ 2
    intro v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl
    · simp [i₀]
    · simpa [i₀, Fin.val_one] using hstep0
    · rw [hstep1, hstep0]
      simp only [i₀, Fin.val_two, Nat.cast_ofNat]
      ring
    · rw [hstep2, hstep1, hstep0]
      have h3 : ((3 : Fin 4).val : ZMod m) = 3 := by simp
      rw [h3]
      change i₀ + j + j + j = i₀ + 3 * j
      ring
  refine ⟨i₀, congrArg detDist ?_⟩
  apply (lineDeltaHomEquiv 3 m).injective
  ext v
  rw [lineDeltaHomEquiv_compDetCollectionExam, lineDeltaHomEquiv_apply, hv_ψ v]
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl | rfl
  · change i₀ = i₀ + ((0 : Fin 4).val : ZMod m) * j
    rw [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  · change i₀ + j = i₀ + ((1 : Fin 4).val : ZMod m) * j
    rw [Fin.val_one, Nat.cast_one, one_mul]
  · change i₀ + 2 * j = i₀ + ((2 : Fin 4).val : ZMod m) * j
    rw [Fin.val_two, Nat.cast_ofNat]
  · change i₀ + 3 * j = i₀ + ((3 : Fin 4).val : ZMod m) * j
    have h3 : (3 : Fin 4).val = 3 := rfl
    rw [h3, Nat.cast_ofNat]

/-- Non-vacuity instantiation of `suspLine3DetVertex` on `compDetCollectionExam` for every odd
$m \ge 3$, certifying that the contextual-vertex hypotheses hold jointly on an explicit
infinite family over $\Sigma L^{(3)}$. -/
noncomputable def suspLine3DetVertexCompExam {m : ℕ} (hm : Odd m) :
    sDist (suspSSet (lineSSet 3)) (deltaZMod m) :=
  have : NeZero m := ⟨by rintro rfl; exact absurd hm (by decide)⟩
  suspLine3DetVertex (compDetCollectionExam m) (isCompleteDetCollection_compDetCollectionExam hm)

/-- Non-vacuity theorem instantiating `suspLine3DetVertexCompExam` for every odd $m \ge 3$. -/
theorem isContextual_and_isVertex_suspLine3DetVertexCompExam {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    IsContextual (suspLine3DetVertexCompExam hm) ∧ IsVertex (suspLine3DetVertexCompExam hm) := by
  have hm_ne : m ≠ 0 := by omega
  let : NeZero m := ⟨hm_ne⟩
  exact isContextual_and_isVertex_suspLine3DetVertex (by omega : 2 ≤ m)
    (compDetCollectionExam m) (isCompleteDetCollection_compDetCollectionExam hm)
    (isClosedVertexSet_compDetCollectionExam m)

/-- Complete collection $\varphi^{i,j}$ on $(L^{(3)}, \Delta_{\mathbb{Z}_2})$ assigning $(i, j)$
on $\sigma_1, \sigma_3$ and $(j, i)$ on $\sigma_2$. -/
def nonClosedExamPhi (i j : ZMod 2) : lineSSet 3 ⟶ deltaZMod 2 :=
  (lineDeltaHomEquiv 3 2).symm ![i, j, i, j]

theorem nonClosedExamPhi_def (i j : ZMod 2) :
    nonClosedExamPhi i j = (lineDeltaHomEquiv 3 2).symm ![i, j, i, j] := by
  rfl

@[simp, grind =]
theorem nonClosedExamPhi_edge_zero (i j : ZMod 2) :
    (nonClosedExamPhi i j).app (op ⦋1⦌) (lineEdge 3 0) = deltaZMod1 i j := by
  rw [nonClosedExamPhi_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem nonClosedExamPhi_edge_one (i j : ZMod 2) :
    (nonClosedExamPhi i j).app (op ⦋1⦌) (lineEdge 3 1) = deltaZMod1 j i := by
  rw [nonClosedExamPhi_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem nonClosedExamPhi_edge_two (i j : ZMod 2) :
    (nonClosedExamPhi i j).app (op ⦋1⦌) (lineEdge 3 2) = deltaZMod1 i j := by
  rw [nonClosedExamPhi_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

/-- `nonClosedExamPhi` is a complete collection on $(L^{(3)}, \Delta_{\mathbb{Z}_2})$ with witness
matrices $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$,
$B = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$, and $h = 1$. -/
theorem isCompleteDetCollectionWith_nonClosedExamPhi :
    IsCompleteDetCollectionWith 2 nonClosedExamPhi !![0, 1; 1, 0] !![1, 0; 0, 1] 1 := by
  have hA00 : (!![(0 : ZMod 2), 1; 1, 0]) 0 0 = 0 := rfl
  have hA01 : (!![(0 : ZMod 2), 1; 1, 0]) 0 1 = 1 := rfl
  have hA10 : (!![(0 : ZMod 2), 1; 1, 0]) 1 0 = 1 := rfl
  have hA11 : (!![(0 : ZMod 2), 1; 1, 0]) 1 1 = 0 := rfl
  have hB00 : (!![(1 : ZMod 2), 0; 0, 1]) 0 0 = 1 := rfl
  have hB01 : (!![(1 : ZMod 2), 0; 0, 1]) 0 1 = 0 := rfl
  have hB10 : (!![(1 : ZMod 2), 0; 0, 1]) 1 0 = 0 := rfl
  have hB11 : (!![(1 : ZMod 2), 0; 0, 1]) 1 1 = 1 := rfl
  rw [isCompleteDetCollectionWith_iff]
  refine ⟨fun y ↦ ⟨y 0, y 1, ?_⟩, fun i j ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [nonClosedExamPhi_edge_zero]
    exact (deltaZMod1_eta y).symm
  · rw [nonClosedExamPhi_edge_one, hA00, hA01, hA10, hA11]
    congr 1 <;> ring
  · rw [nonClosedExamPhi_edge_two, hB00, hB01, hB10, hB11]
    congr 1 <;> ring
  · rw [hA00, hA01, hA10, hA11]; decide
  · rw [hB00, hB01, hB10, hB11]; decide
  · rw [hA00, hA01, hB00, hB01, hB10, hB11]; decide

/-- Existential form of `isCompleteDetCollectionWith_nonClosedExamPhi`. -/
theorem isCompleteDetCollection_nonClosedExamPhi :
    IsCompleteDetCollection 2 nonClosedExamPhi := by
  rw [isCompleteDetCollection_iff]
  exact ⟨!![0, 1; 1, 0], !![1, 0; 0, 1], 1, isCompleteDetCollectionWith_nonClosedExamPhi⟩

/-- Counterexample map $\varphi \in \mathbf{sSet}(L^{(3)}, \Delta_{\mathbb{Z}_2})$ with
$\varphi_{\sigma_1} = (0,0)$, $\varphi_{\sigma_2} = (0,1)$, and $\varphi_{\sigma_3} = (1,0)$. -/
def nonClosedExamWitness : lineSSet 3 ⟶ deltaZMod 2 :=
  (lineDeltaHomEquiv 3 2).symm ![0, 0, 1, 0]

theorem nonClosedExamWitness_def :
    nonClosedExamWitness = (lineDeltaHomEquiv 3 2).symm ![0, 0, 1, 0] := by
  rfl

theorem nonClosedExamWitness_edges :
    nonClosedExamWitness.app (op ⦋1⦌) (lineEdge 3 0) = deltaZMod1 0 0 ∧
      nonClosedExamWitness.app (op ⦋1⦌) (lineEdge 3 1) = deltaZMod1 0 1 ∧
      nonClosedExamWitness.app (op ⦋1⦌) (lineEdge 3 2) = deltaZMod1 1 0 := by
  rw [nonClosedExamWitness_def, lineDeltaHomEquiv_symm_app_edge,
    lineDeltaHomEquiv_symm_app_edge, lineDeltaHomEquiv_symm_app_edge]
  refine ⟨rfl, rfl, rfl⟩

/-- $\delta^\varphi \in \mathrm{Vsupp}(\frac{1}{2}\delta^{\varphi^{0,0}} +
\frac{1}{2}\delta^{\varphi^{1,0}})$ for `nonClosedExamWitness` and `nonClosedExamPhi`. -/
theorem detDist_nonClosedExamWitness_mem_vsupp :
    detDist nonClosedExamWitness ∈
      Vsupp (detAvgRow 2 (fun i j ↦ detDist (nonClosedExamPhi i j)) 0) := by
  rw [mem_vsupp_iff]
  refine ⟨isVertex_detDist _, ?_⟩
  rw [supportLe_iff]
  intro n x y hne
  rw [detDist_app, StdSimplex.weights_single] at hne
  have hy : y = nonClosedExamWitness.app (op ⦋n⦌) x := by
    by_contra hny
    exact hne (Finsupp.single_eq_of_ne hny)
  subst hy
  have hmatch :
      (nonClosedExamPhi 0 0).app (op ⦋n⦌) x = nonClosedExamWitness.app (op ⦋n⦌) x ∨
        (nonClosedExamPhi 1 0).app (op ⦋n⦌) x = nonClosedExamWitness.app (op ⦋n⦌) x := by
    by_cases h1 : (x.1 (Fin.last n) : ℕ) ≤ 1
    · left
      funext k
      rw [lineDeltaHom_app_coord, lineDeltaHom_app_coord, nonClosedExamPhi_def,
        nonClosedExamWitness_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hk : (x.1 k : ℕ) ≤ 1 := le_trans (x.1.monotone (Fin.le_last k)) h1
      have h01 : (x.1 k : ℕ) = 0 ∨ (x.1 k : ℕ) = 1 := by omega
      rcases h01 with hk0 | hk1
      · rw [show x.1 k = 0 from Fin.ext hk0]; rfl
      · rw [show x.1 k = 1 from Fin.ext hk1]; rfl
    · right
      funext k
      rw [lineDeltaHom_app_coord, lineDeltaHom_app_coord, nonClosedExamPhi_def,
        nonClosedExamWitness_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hge1 : 1 ≤ (x.1 k : ℕ) := by
        have hx2 : (x.1 (Fin.last n) : ℕ) ≤ (x.1 0 : ℕ) + 1 := x.2
        have hx0 : (x.1 0 : ℕ) ≤ (x.1 k : ℕ) := x.1.monotone (Fin.zero_le k)
        omega
      have hlt4 : (x.1 k : ℕ) < 4 := (x.1 k).isLt
      have h123 : (x.1 k : ℕ) = 1 ∨ (x.1 k : ℕ) = 2 ∨ (x.1 k : ℕ) = 3 := by omega
      rcases h123 with hk1 | hk2 | hk3
      · rw [show x.1 k = 1 from Fin.ext hk1]; rfl
      · rw [show x.1 k = 2 from Fin.ext hk2]; rfl
      · rw [show x.1 k = 3 from Fin.ext hk3]; rfl
  rcases hmatch with hm | hm
  · rw [detAvgRow_def, sDist.weights_iConvexComb_app, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    have hpos : 0 < (uniformStdSimplex (ZMod 2)).weights 0 *
        ((detDist (nonClosedExamPhi 0 0)).app (op ⦋n⦌) x).weights
          (nonClosedExamWitness.app (op ⦋n⦌) x) := by
      rw [uniformStdSimplex_weights_apply, ZMod.card, detDist_app, hm,
        StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]
      norm_num
    have hle : (uniformStdSimplex (ZMod 2)).weights 0 *
          ((detDist (nonClosedExamPhi 0 0)).app (op ⦋n⦌) x).weights
            (nonClosedExamWitness.app (op ⦋n⦌) x) ≤
        ∑ i : ZMod 2, (uniformStdSimplex (ZMod 2)).weights i *
          ((detDist (nonClosedExamPhi i 0)).app (op ⦋n⦌) x).weights
            (nonClosedExamWitness.app (op ⦋n⦌) x) :=
      Finset.single_le_sum
        (fun i _ ↦ mul_nonneg ((uniformStdSimplex (ZMod 2)).weights_nonneg i)
          (((detDist (nonClosedExamPhi i 0)).app (op ⦋n⦌) x).weights_nonneg _))
        (Finset.mem_univ (0 : ZMod 2))
    exact (lt_of_lt_of_le hpos hle).ne'
  · rw [detAvgRow_def, sDist.weights_iConvexComb_app, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    have hpos : 0 < (uniformStdSimplex (ZMod 2)).weights 1 *
        ((detDist (nonClosedExamPhi 1 0)).app (op ⦋n⦌) x).weights
          (nonClosedExamWitness.app (op ⦋n⦌) x) := by
      rw [uniformStdSimplex_weights_apply, ZMod.card, detDist_app, hm,
        StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]
      norm_num
    have hle : (uniformStdSimplex (ZMod 2)).weights 1 *
          ((detDist (nonClosedExamPhi 1 0)).app (op ⦋n⦌) x).weights
            (nonClosedExamWitness.app (op ⦋n⦌) x) ≤
        ∑ i : ZMod 2, (uniformStdSimplex (ZMod 2)).weights i *
          ((detDist (nonClosedExamPhi i 0)).app (op ⦋n⦌) x).weights
            (nonClosedExamWitness.app (op ⦋n⦌) x) :=
      Finset.single_le_sum
        (fun i _ ↦ mul_nonneg ((uniformStdSimplex (ZMod 2)).weights_nonneg i)
          (((detDist (nonClosedExamPhi i 0)).app (op ⦋n⦌) x).weights_nonneg _))
        (Finset.mem_univ (1 : ZMod 2))
    exact (lt_of_lt_of_le hpos hle).ne'

/-- The slice $\{\delta^{\varphi^{0,0}}, \delta^{\varphi^{1,0}}\}$ for `nonClosedExamPhi` is
not a closed set of vertices. -/
theorem not_isClosedVertexSet_nonClosedExamPhi :
    ¬ IsClosedVertexSet (fun i : ZMod 2 ↦ detDist (nonClosedExamPhi i 0)) := by
  intro hclosed
  have hv := detDist_nonClosedExamWitness_mem_vsupp
  rw [detAvgRow_def] at hv
  have hmem := ((isClosedVertexSet_iff _).1 hclosed).2 (uniformStdSimplex (ZMod 2)) hv
  rcases hmem with ⟨i, hi⟩
  have hmap := detDist_injective _ _ hi
  have hv0 := congrArg (fun φ : lineSSet 3 ⟶ deltaZMod 2 ↦ lineDeltaHomEquiv 3 2 φ 0) hmap
  have hv2 := congrArg (fun φ : lineSSet 3 ⟶ deltaZMod 2 ↦ lineDeltaHomEquiv 3 2 φ 2) hmap
  rw [nonClosedExamPhi_def, nonClosedExamWitness_def, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at hv0 hv2
  have h0 : i = 0 := hv0
  have h1 : i = 1 := hv2
  exact absurd (h0.symm.trans h1) (by decide)

end Papers.arxiv_2412_10963
