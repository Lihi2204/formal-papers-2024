module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.AlphaForbiddenForest

/-!
# Alpha Spectral Bounds, Eigenvector Equations, and Perron Weight Structure

Second part of Section 3 (`\label{Section SPEX ALPHA SPEX}`, lines 622–755) of Byrne, Desai, and
Tait, *A general theorem in spectral extremal graph theory* (`arXiv:2401.07266v2`, `main2.tex`):

1. **Lemma 3.2 (`\label{bounds for alpha spectral radius of any graph}`, lines 622–627)**:
   Nikiforov's bounds `α Δ(G) ≤ λ_α(G) ≤ α Δ(G) + (1 - α) λ(G)`.
2. **Lemma 3.3 (`\label{upper bound for lambda(G)}`, lines 629–634)**: upper bound
   `λ(K_k + (K₂ ∪ \overline{K_{m-2}})) ≤ √(k m) + k` and `λ(G) ≤ √(k (n - k)) + k`.
3. **Lemma 3.4 (`\label{lemma useful eigenvalue-eigenvector equation}`, lines 636–644)**:
   first-order, second-order, ordered-pair Rayleigh, and repaired `2 (1 - α)` unordered-edge
   Rayleigh equations (`alphaSpectralRadius_eigenvector_equations`), plus the `K₂` at `α = 1 / 2`
   errata counterexample (`lemma_3_4_unordered_missing_two_counterexample`) and max-`1` Perron
   vector existence (`exists_max_one_nonneg_eigenvector_alphaSpectralRadius`).
4. **Lemma 3.5 (`\label{bounds on alpha spex}`, lines 648–657)**: asymptotic lower bounds on
   `spex_α(n, ℱ)` (`max_le_spexAlphaFamily_eventually`).
5. **Lemma 3.6 (`\label{degree of vertices in L}`, lines 659–684)** and **Lemma 3.7
   (`\label{size of color class of F}`, lines 686–692)**: `d(v) ≥ (1 - 1 / ((k + 1) √n)) n` on `L`
   and non-freeness of `K_{k+1, ∞}` (`F' ⊑ K_{k+1, m}`).
6. **Lemmas 3.8–3.10 (`\label{exact size of L}`, `\label{Perron entries of L}`,
   `\label{alpha initial S eigenweight upper bound}`, lines 694–755)**: exact cardinality `|L| = k`,
   Perron lower bound `1 - α ≤ x v` on `L`, and `x v ≤ C_S / n` on `S = univ \ L`.

## Main declarations

- `Papers.«arxiv-2401.07266».alpha_bounds_alphaSpectralRadius` (Lemma 3.2)
- `Papers.«arxiv-2401.07266».adjSpectralRadius_joinTopEdgeBot_le`,
  `Papers.«arxiv-2401.07266».adjSpectralRadius_join_top_bot_le`,
  `Papers.«arxiv-2401.07266».adjSpectralRadius_le_sqrt_add_of_spex_hyp` (Lemma 3.3)
- `Papers.«arxiv-2401.07266».alphaSpectralRadius_eigenvector_equations`,
  `Papers.«arxiv-2401.07266».lemma_3_4_unordered_missing_two_counterexample`,
  `Papers.«arxiv-2401.07266».exists_max_one_nonneg_eigenvector_alphaSpectralRadius` (Lemma 3.4)
- `Papers.«arxiv-2401.07266».eventually_familyFree_join_top_bot_of_spex_hyp`,
  `Papers.«arxiv-2401.07266».max_le_spexAlphaFamily_eventually` (Lemma 3.5)
- `Papers.«arxiv-2401.07266».exists_degree_ge_of_gt_threshold` (Lemma 3.6)
- `Papers.«arxiv-2401.07266».not_familyFree_completeBipartite_infinite_of_spex_hyp` (Lemma 3.7)
- `Papers.«arxiv-2401.07266».exists_card_filter_gt_eq_k` (Lemma 3.8)
- `Papers.«arxiv-2401.07266».exists_one_sub_alpha_le_of_gt_threshold` (Lemma 3.9)
- `Papers.«arxiv-2401.07266».exists_eigenweight_le_div_of_le_threshold` (Lemma 3.10)

## Source correspondence

Corresponds to `main2.tex`, Section 3 (`\label{Section SPEX ALPHA
SPEX}`), lines 622–755.

## Formalization notes

In `arXiv:2401.07266v2` (`main2.tex`, Lemma 3.4, line 642), the third displayed equation writes
`(1 - α) ∑_{uv ∈ E(G)} y_u y_v` inside the Rayleigh quotient for `λ_α(G)`. Interpreting `E(G)` as
the set of unordered edges (`G.edgeFinset`, per Section 1.1 notation) omits a factor of `2`: on the
connected graph `K₂` (`(⊤ : SimpleGraph (Fin 2))`) at `α = 1 / 2` with positive Perron vector
`y = (1, 1)`, `λ_{1/2}(K₂) = 1` whereas the unscaled unordered-edge formula evaluates to `3 / 4`
(`lemma_3_4_unordered_missing_two_counterexample`). Both the ordered-pair sum and the repaired
`2 * (1 - α)` unordered-edge identity are proved in `alphaSpectralRadius_eigenvector_equations`.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Lemma 3.2: Nikiforov Bounds for `λ_α(G)` -/

/-- **Lemma 3.2 (`\label{bounds for alpha spectral radius of any graph}`)** (`main2.tex`,
lines 622–627): for any finite graph `G` and `0 ≤ α ≤ 1`,
`α * Δ(G) ≤ λ_α(G) ≤ α * Δ(G) + (1 - α) * λ(G)`. -/
theorem alpha_bounds_alphaSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (G.maxDegree : ℝ) ≤ G.convexAdjSpectralRadius α ∧
      G.convexAdjSpectralRadius α ≤ α * (G.maxDegree : ℝ) + (1 - α) * G.adjSpectralRadius :=
  ⟨G.alpha_mul_maxDegree_le_convexAdjSpectralRadius α,
    G.convexAdjSpectralRadius_le_alpha_mul_maxDegree_add hα0 hα1⟩

/-! ### 2. Lemma 3.3: Adjacency Spectral Radius Upper Bound -/

private def diagPartsGraph (k m : ℕ) : SimpleGraph (Fin k ⊕ Fin m) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inr a, .inr b => (edgePlusBot m).Adj a b
    | _, _ => False
  symm.symm x y h := by
    rcases x with a | a <;> rcases y with b | b
    · exact h.symm
    · exact h.elim
    · exact h.elim
    · exact h.symm
  loopless.irrefl x h := by
    rcases x with a | a
    · exact h rfl
    · exact (edgePlusBot m).loopless.irrefl a h

private instance instDecidableRelDiagPartsGraphAdj (k m : ℕ) :
    DecidableRel (diagPartsGraph k m).Adj := fun x y ↦
  match x, y with
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inr a, .inr b => inferInstanceAs (Decidable ((edgePlusBot m).Adj a b))
  | .inl _, .inr _ => isFalse not_false
  | .inr _, .inl _ => isFalse not_false

private lemma maxDegree_diagPartsGraph_le {k m : ℕ} (hk : 1 ≤ k) :
    (diagPartsGraph k m).maxDegree ≤ k := by
  refine (diagPartsGraph k m).maxDegree_le_of_forall_degree_le k fun x ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  rcases x with a | b
  · refine (card_le_card (t := Finset.univ.image Sum.inl) fun y hy ↦ ?_).trans
      (card_image_le.trans (by simp))
    rw [SimpleGraph.mem_neighborFinset] at hy
    rcases y with a' | b'
    · exact mem_image_of_mem _ (mem_univ a')
    · exact hy.elim
  · have hdeg := ((edgePlusBot m).degree_le_maxDegree b).trans (maxDegree_edgePlusBot_le_one m)
    rw [← card_neighborFinset_eq_degree] at hdeg
    let t : Finset (Fin k ⊕ Fin m) := ((edgePlusBot m).neighborFinset b).image Sum.inr
    refine (card_le_card (t := t) fun y hy ↦ ?_).trans (card_image_le.trans (hdeg.trans hk))
    rw [SimpleGraph.mem_neighborFinset] at hy
    rcases y with a' | b'
    · exact hy.elim
    · exact mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset _ b b').mpr hy)

/-- Upper bound `λ(K_k + (K₂ ∪ \overline{K_{m - 2}})) ≤ √(k m) + k` for `1 ≤ k` (`main2.tex`,
line 633). -/
theorem adjSpectralRadius_joinTopEdgeBot_le {k m : ℕ} (hk : 1 ≤ k) :
    (joinTopEdgeBot k m).adjSpectralRadius ≤ Real.sqrt ((k : ℝ) * (m : ℝ)) + (k : ℝ) := by
  classical
  let H := joinTopEdgeBot k m
  let B := completeBipartiteGraph (Fin k) (Fin m)
  let J := diagPartsGraph k m
  have : Nonempty (Fin k ⊕ Fin m) := ⟨.inl ⟨0, hk⟩⟩
  obtain ⟨v, -, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hmat : H.adjMatrix ℝ = B.adjMatrix ℝ + J.adjMatrix ℝ := by
    ext (a | b) (a' | b') <;> simp [H, B, J, diagPartsGraph, adjMatrix_apply]
  have hH_eq : H.adjSpectralRadius = v ⬝ᵥ (B.adjMatrix ℝ *ᵥ v) + v ⬝ᵥ (J.adjMatrix ℝ *ᵥ v) := by
    have h1 : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) = H.adjSpectralRadius := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    rw [← h1, hmat, Matrix.add_mulVec, dotProduct_add]
  have hB_le : v ⬝ᵥ (B.adjMatrix ℝ *ᵥ v) ≤ Real.sqrt ((k : ℝ) * (m : ℝ)) := by
    have h := B.adjSpectralRadius_dotProduct_mulVec_le v
    rwa [hv1, mul_one, adjSpectralRadius_completeBipartiteGraph, Fintype.card_fin,
      Fintype.card_fin] at h
  have hJ_le : v ⬝ᵥ (J.adjMatrix ℝ *ᵥ v) ≤ (k : ℝ) := by
    have h1 := J.adjSpectralRadius_dotProduct_mulVec_le v
    rw [hv1, mul_one, ← convexAdjSpectralRadius_zero] at h1
    exact h1.trans ((J.convexAdjSpectralRadius_le_maxDegree le_rfl zero_le_one).trans
      (Nat.cast_le.mpr (maxDegree_diagPartsGraph_le hk)))
  linarith

/-- Monotonicity corollary `λ(K_k + \overline{K_m}) ≤ √(k m) + k` for `1 ≤ k`. -/
theorem adjSpectralRadius_join_top_bot_le {k m : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))).adjSpectralRadius ≤
      Real.sqrt ((k : ℝ) * (m : ℝ)) + (k : ℝ) := by
  classical
  have hle : (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m)) ≤ joinTopEdgeBot k m := by
    rw [joinTopEdgeBot_def]
    rintro (a | b) (a' | b') h <;> simp_all
  exact (adjSpectralRadius_mono hle).trans (adjSpectralRadius_joinTopEdgeBot_le hk)

/-- Under either case (a) or case (b) of Theorem 1.5, `K_k + \overline{K_{n - k}}` is eventually
`ℱ`-free. -/
theorem eventually_familyFree_join_top_bot_of_spex_hyp {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∀ᶠ n in Filter.atTop,
      FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
  classical
  rcases hSPEX with ha | hb
  · exact ha.mono fun n hn ↦ (isGraphInSPEX_iff.mp hn).1
  · refine hb.mono fun n hn ↦ ?_
    have hle : (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) ≤
        joinTopEdgeBot k (n - k) := by
      rw [joinTopEdgeBot_def]; rintro (a | b) (a' | b') h <;> simp_all
    exact fun F hF ⟨f⟩ ↦ (isGraphInSPEX_iff.mp hn).1 F hF ⟨(Copy.ofLE _ _ hle).comp f⟩

/-- **Lemma 3.3 (`\label{upper bound for lambda(G)}`)** (`main2.tex`, lines 629–634): under
Theorem 1.5's `SPEX` hypothesis, for `n = |V|` sufficiently large, every `ℱ`-free graph `G` on `V`
satisfies `λ(G) ≤ √(k (n - k)) + k`. -/
theorem adjSpectralRadius_le_sqrt_add_of_spex_hyp.{u} {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ N : ℕ, k ≤ N ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → FamilyFree ℱ G →
      G.adjSpectralRadius ≤
        Real.sqrt ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) + (k : ℝ) := by
  classical
  have hspex_le : ∀ᶠ n in Filter.atTop, k ≤ n →
      spexFamily n ℱ ≤ Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) + (k : ℝ) := by
    rcases hSPEX with ha | hb
    · refine ha.mono fun n hn hkn ↦ ?_
      have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      have heq := (isGraphInSPEX_iff.mp hn).2
      rw [hcard] at heq
      rw [← heq, ← Nat.cast_sub hkn]
      exact adjSpectralRadius_join_top_bot_le hk
    · refine hb.mono fun n hn hkn ↦ ?_
      have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      have heq := (isGraphInSPEX_iff.mp hn).2
      rw [hcard] at heq
      rw [← heq, ← Nat.cast_sub hkn]
      exact adjSpectralRadius_joinTopEdgeBot_le hk
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hspex_le
  refine ⟨max k N₀, le_max_left k N₀, fun {V} _ G _ hn hG ↦ ?_⟩
  exact (adjSpectralRadius_le_spexFamily_of_fintype hG).trans
    (hN₀ (Fintype.card V) ((le_max_right k N₀).trans hn) ((le_max_left k N₀).trans hn))

/-! ### 3. Lemma 3.4: Eigenvector & Rayleigh Equations + `K₂` Errata Counterexample -/

/-- **Lemma 3.4 (`\label{lemma useful eigenvalue-eigenvector equation}`)** (`main2.tex`,
lines 636–644): for any nonzero eigenvector `y` of `G.convexAdjMatrix α` for `λ_α(G)`, proves
the first-order neighbor equation, second-order walk equation, ordered-pair Rayleigh identity, and
repaired `2 * (1 - α)` unordered-`edgeFinset` Rayleigh identity. -/
theorem alphaSpectralRadius_eigenvector_equations {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} {y : V → ℝ} (hy_ne : y ≠ 0)
    (hy : G.convexAdjMatrix α *ᵥ y = G.convexAdjSpectralRadius α • y) :
    (∀ v : V, G.convexAdjSpectralRadius α * y v =
      α * (G.degree v : ℝ) * y v + (1 - α) * ∑ u ∈ G.neighborFinset v, y u) ∧
    (∀ v : V, G.convexAdjSpectralRadius α ^ 2 * y v =
      α * (G.degree v : ℝ) * G.convexAdjSpectralRadius α * y v +
        α * (1 - α) * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) * y u +
        (1 - α) ^ 2 * ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset w, y u) ∧
    (G.convexAdjSpectralRadius α = (1 / (y ⬝ᵥ y)) *
      (α * ∑ v : V, (G.degree v : ℝ) * y v ^ 2 +
        (1 - α) * ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0)) ∧
    (G.convexAdjSpectralRadius α = (1 / (y ⬝ᵥ y)) *
      (α * ∑ v : V, (G.degree v : ℝ) * y v ^ 2 +
        2 * (1 - α) * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ y u * y v, fun _ _ ↦ mul_comm _ _⟩ e)) := by
  have hyy_pos : 0 < y ⬝ᵥ y := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy_ne
  have hquad_eq : y ⬝ᵥ (G.convexAdjMatrix α *ᵥ y) = G.convexAdjSpectralRadius α * (y ⬝ᵥ y) := by
    rw [hy, dotProduct_smul, smul_eq_mul]
  have hray_ord : G.convexAdjSpectralRadius α = (1 / (y ⬝ᵥ y)) *
      (α * ∑ v : V, (G.degree v : ℝ) * y v ^ 2 +
        (1 - α) * ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) := by
    rw [← G.dotProduct_convexAdjMatrix_mulVec_eq_sum α y, hquad_eq]; field_simp [hyy_pos.ne']
  have hadj_sum : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ y u * y v, fun _ _ ↦ mul_comm _ _⟩ e := by
    have h1 := G.dotProduct_convexAdjMatrix_mulVec_eq_sum 0 y
    have h2 := G.dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset 0 y
    rw [zero_mul, zero_add, sub_zero, one_mul] at h1
    rw [h1] at h2
    rw [h2, Finset.mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => simp
  refine ⟨fun v ↦ ?_, fun v ↦ convexAdjMatrix_mulVec_sq_apply hy v, hray_ord, ?_⟩
  · have hv := congrFun hy v
    rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hv
    exact hv.symm
  · rw [hray_ord, hadj_sum]; ring

/-- **Errata counterexample for Lemma 3.4** (`main2.tex`, line 642): on the connected graph
`K₂ = (⊤ : SimpleGraph (Fin 2))` at `α = 1 / 2 ∈ (0, 1)` with positive Perron vector `y = 1`,
`λ_{1/2}(K₂) = 1` whereas the unscaled unordered-edge Rayleigh expression evaluates to `3 / 4`. -/
theorem lemma_3_4_unordered_missing_two_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let α : ℝ := 1 / 2
    let y : Fin 2 → ℝ := 1
    G.Connected ∧ (∀ v, 0 < y v) ∧
      G.convexAdjMatrix α *ᵥ y = G.convexAdjSpectralRadius α • y ∧
      G.convexAdjSpectralRadius α = 1 ∧
      (1 / (y ⬝ᵥ y)) * (α * ∑ v : Fin 2, (G.degree v : ℝ) * y v ^ 2 +
        (1 - α) * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ y u * y v, fun _ _ ↦ mul_comm _ _⟩ e) = 3 / 4 ∧
      G.convexAdjSpectralRadius α ≠
        (1 / (y ⬝ᵥ y)) * (α * ∑ v : Fin 2, (G.degree v : ℝ) * y v ^ 2 +
          (1 - α) * ∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦ y u * y v, fun _ _ ↦ mul_comm _ _⟩ e) := by
  intro G α y
  have hrho : G.convexAdjSpectralRadius α = 1 := convexAdjSpectralRadius_top_fin_two_half.2
  have hdeg : ∀ i : Fin 2, G.degree i = 1 := fun i ↦ by fin_cases i <;> decide
  have heig : G.convexAdjMatrix α *ᵥ y = G.convexAdjSpectralRadius α • y := by
    rw [hrho]; ext i
    simp only [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, y, Pi.one_apply, mul_one,
      sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hdeg i]
    norm_num [α]
  have hedge : G.edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [G]
  have hrhs : (1 / (y ⬝ᵥ y)) * (α * ∑ v : Fin 2, (G.degree v : ℝ) * y v ^ 2 +
      (1 - α) * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ y u * y v, fun _ _ ↦ mul_comm _ _⟩ e) = 3 / 4 := by
    rw [hedge, sum_singleton, Fin.sum_univ_two, hdeg 0, hdeg 1]
    simp only [dotProduct, Fin.sum_univ_two, y, Pi.one_apply, Sym2.lift_mk]
    norm_num [α]
  refine ⟨connected_top, fun _ ↦ zero_lt_one, heig, hrho, hrhs, ?_⟩
  rw [hrho, hrhs]; norm_num

/-- Existence of a nonnegative eigenvector `x` of `G.convexAdjMatrix α` for `λ_α(G)` normalized so
that its maximum entry is `x z = 1` (`main2.tex`, line 646). -/
theorem exists_max_one_nonneg_eigenvector_alphaSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ (x : V → ℝ) (z : V), (∀ v, 0 ≤ x v) ∧ (∀ v, x v ≤ 1) ∧ x z = 1 ∧
      G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x := by
  obtain ⟨u, hu_nn, hu1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjSpectralRadius hα0 hα1
  obtain ⟨z, -, hz_max⟩ := exists_max_image Finset.univ u Finset.univ_nonempty
  have huz_pos : 0 < u z := by
    by_contra hle
    have hu0 : u = 0 := funext fun v ↦
      le_antisymm ((hz_max v (mem_univ v)).trans (not_lt.mp hle)) (hu_nn v)
    simp [hu0] at hu1
  let x : V → ℝ := (u z)⁻¹ • u
  refine ⟨x, z, fun v ↦ mul_nonneg (inv_nonneg.mpr huz_pos.le) (hu_nn v), fun v ↦ ?_,
    inv_mul_cancel₀ huz_pos.ne', ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hz_max v (mem_univ v)) (inv_nonneg.mpr huz_pos.le)).trans_eq
      (inv_mul_cancel₀ huz_pos.ne')
  · dsimp only [x]; rw [Matrix.mulVec_smul, heig, smul_comm]

/-! ### 4. Lemma 3.5: Lower Bounds on `spex_α(n, ℱ)` -/

/-- **Lemma 3.5 (`\label{bounds on alpha spex}`)** (`main2.tex`, lines 648–657): under
Theorem 1.5's `SPEX` hypothesis (`1 ≤ k`, `0 < α < 1`), for `n` sufficiently large,
`spex_α(n, ℱ)` is at least the maximum of the three asymptotic `K_k + \overline{K_{n - k}}` lower
bounds. -/
theorem max_le_spexAlphaFamily_eventually {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      max (max
        (α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 -
          2 * (k : ℝ) * ((k : ℝ) + 1) /
            (α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)))
        (α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 - α))
        (α * ((n : ℝ) - 1)) ≤ spexAlphaFamily n α ℱ := by
  obtain ⟨N₁, hN₁_k, h1⟩ := exists_le_convexAdjSpectralRadius_join_top_bot hk hα0 hα1
  obtain ⟨N₂, _, h2⟩ := exists_sub_alpha_le_convexAdjSpectralRadius_join_top_bot hk hα0 hα1
  have hfree_ev := eventually_familyFree_join_top_bot_of_spex_hyp hSPEX
  refine (Filter.eventually_ge_atTop (max N₁ N₂)).mp (hfree_ev.mono fun n hfree hn ↦ ?_)
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hkn : k ≤ n := hN₁_k.trans hn1
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hspex : ((⊤ : SimpleGraph (Fin k)).join
      (⊥ : SimpleGraph (Fin (n - k)))).convexAdjSpectralRadius α ≤ spexAlphaFamily n α ℱ := by
    simpa [hcard] using convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype (α := α) hfree
  exact max_le (max_le ((h1 n hn1).trans hspex) ((h2 n hn2).trans hspex))
    ((alpha_mul_sub_one_le_convexAdjSpectralRadius_join_top_bot hk hkn α).trans hspex)

/-! ### 5. Lemma 3.6: Minimum Degree of Vertices in `L` -/

/-- **Lemma 3.6 (`\label{degree of vertices in L}`)** (`main2.tex`, lines 659–684): for any `σ > 0`
and `n = |V|` sufficiently large, every graph `G` in `SPEX_α(n, ℱ)` with nonnegative `λ_α(G)`
eigenvector `x ≤ 1` satisfies `d(v) ≥ (1 - 1 / ((k + 1) √n)) n` for all `v` with `x v > σ`. -/
theorem exists_degree_ge_of_gt_threshold.{u} {k : ℕ} (hk : 1 ≤ k) {α σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ N : ℕ, k ≤ N ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (x : V → ℝ),
      N ≤ Fintype.card V → IsGraphInSPEXAlpha α ℱ G →
      (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) →
      G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x →
      ∀ v ∈ Finset.univ.filter (fun u : V ↦ σ < x u),
        (1 - 1 / (((k : ℝ) + 1) * Real.sqrt (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) ≤
          (G.degree v : ℝ) := by
  obtain ⟨c, hc_pos, hloc⟩ := exists_local_edge_bound_of_alpha_hyp.{u} hℱ
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (max_le_spexAlphaFamily_eventually hk hα0 hα1 hSPEX)
  let B₁ : ℝ := 2 * ((k : ℝ) + 1)
  let B₂ : ℝ := 4 * ((k : ℝ) + 1) * (1 - α) * (3 * c + 1) / (α ^ 2 * σ) + 1
  obtain ⟨M, hM⟩ := exists_nat_ge (max (B₁ ^ 2) (B₂ ^ 2))
  refine ⟨max (max k 2) (max N₀ M), (le_max_left k 2).trans (le_max_left _ _),
    fun {V} _ _ G _ x hn hG hx_nn hx_le1 heig v hvL ↦ ?_⟩
  by_contra! hdeg_lt
  have hxv : σ < x v := (mem_filter.mp hvL).2
  have : Nonempty V := ⟨v⟩
  set n : ℕ := Fintype.card V
  have hn_ge2 : 2 ≤ n := (le_max_right k 2).trans ((le_max_left _ _).trans hn)
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ M).trans ((le_max_right _ _).trans hn)
  have hn_M : M ≤ n := (le_max_right N₀ M).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hG_free : FamilyFree ℱ G := (isGraphInSPEXAlpha_iff.mp hG).1
  have hrho_eq : G.convexAdjSpectralRadius α = spexAlphaFamily n α ℱ :=
    (isGraphInSPEXAlpha_iff.mp hG).2
  have hrho_ge : α * ((n : ℝ) - 1) ≤ G.convexAdjSpectralRadius α := by
    rw [hrho_eq]; exact (le_max_right _ _).trans (hN₀ n hn_N₀)
  have hwalk1 : ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) * x u ≤
      (G.degree v : ℝ) + 3 * c * (n : ℝ) := by
    calc ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) * x u
        ≤ ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) * 1 :=
          sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hx_le1 u) (Nat.cast_nonneg _)
      _ = (∑ u ∈ G.neighborFinset v, G.degree u : ℕ) := by simp
      _ ≤ (G.degree v : ℝ) + 3 * c * (n : ℝ) := by
          rw [sum_degree_neighborFinset_eq G v, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat]
          linarith [(hloc G hG_free v).1, (hloc G hG_free v).2]
  have hwalk2 : ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset w, x u ≤
      (G.degree v : ℝ) + 3 * c * (n : ℝ) := by
    calc ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset w, x u
        ≤ ∑ w ∈ G.neighborFinset v, ∑ _u ∈ G.neighborFinset w, (1 : ℝ) :=
          sum_le_sum fun w _ ↦ sum_le_sum fun u _ ↦ hx_le1 u
      _ = (∑ w ∈ G.neighborFinset v, G.degree w : ℕ) := by
          simp [card_neighborFinset_eq_degree]
      _ ≤ (G.degree v : ℝ) + 3 * c * (n : ℝ) := by
          rw [sum_degree_neighborFinset_eq G v, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat]
          linarith [(hloc G hG_free v).1, (hloc G hG_free v).2]
  have hdeg_lt_n : (G.degree v : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (G.degree_lt_card_verts v).le
  have hub : G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α -
    α * (G.degree v : ℝ)) * x v ≤
      (1 - α) * (3 * c + 1) * (n : ℝ) := by
    have hsq := convexAdjMatrix_mulVec_sq_apply heig v
    have hsub1 : 0 ≤ α * (1 - α) := mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)
    have hsub2 : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
    have hcomb : α * (1 - α) + (1 - α) ^ 2 = 1 - α := by ring
    have h1 := mul_le_mul_of_nonneg_left hwalk1 hsub1
    have h2 := mul_le_mul_of_nonneg_left hwalk2 hsub2
    have hlhs : G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α -
      α * (G.degree v : ℝ)) * x v =
        G.convexAdjSpectralRadius α ^ 2 * x v -
          α * (G.degree v : ℝ) * G.convexAdjSpectralRadius α * x v := by ring
    nlinarith
  have hsqrt_B₁ : B₁ ≤ Real.sqrt (n : ℝ) := by
    have hle : B₁ ^ 2 ≤ (n : ℝ) :=
      (le_max_left _ _).trans (hM.trans (Nat.cast_le.mpr hn_M))
    have hB₁_pos : 0 ≤ B₁ := by dsimp only [B₁]; positivity
    exact (Real.le_sqrt hB₁_pos hn_pos.le).mpr hle
  have hsqrt_B₂ : B₂ ≤ Real.sqrt (n : ℝ) := by
    have hle : B₂ ^ 2 ≤ (n : ℝ) :=
      (le_max_right _ _).trans (hM.trans (Nat.cast_le.mpr hn_M))
    have hB₂_pos : 0 ≤ B₂ := by dsimp only [B₂]; positivity
    exact (Real.le_sqrt hB₂_pos hn_pos.le).mpr hle
  have hn_div_sqrt : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
  have hgap : α * (Real.sqrt (n : ℝ) / (2 * ((k : ℝ) + 1))) ≤
      G.convexAdjSpectralRadius α - α * (G.degree v : ℝ) := by
    have h1 : (1 - 1 / (((k : ℝ) + 1) * Real.sqrt (n : ℝ))) * (n : ℝ) =
        (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, mul_comm ((k : ℝ) + 1),
        ← div_div, hn_div_sqrt]
    rw [h1] at hdeg_lt
    have hhalf : Real.sqrt (n : ℝ) / (2 * ((k : ℝ) + 1)) ≤
        Real.sqrt (n : ℝ) / ((k : ℝ) + 1) - 1 := by
      have hmul : 2 * ((k : ℝ) + 1) ≤ Real.sqrt (n : ℝ) := hsqrt_B₁
      rw [div_eq_mul_inv, show (2 * ((k : ℝ) + 1))⁻¹ = 2⁻¹ * ((k : ℝ) + 1)⁻¹ by rw [mul_inv],
        div_eq_mul_inv]
      have hinv_pos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr hk1_pos
      have := mul_le_mul_of_nonneg_right hmul hinv_pos.le
      rw [mul_assoc, mul_inv_cancel₀ hk1_pos.ne', mul_one] at this
      linarith
    nlinarith
  have hrho_half : α * ((n : ℝ) / 2) ≤ G.convexAdjSpectralRadius α := by
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    nlinarith
  have hlb : (α ^ 2 * σ / (4 * ((k : ℝ) + 1))) * (n : ℝ) * Real.sqrt (n : ℝ) ≤
      G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree v : ℝ)) * x v := by
    have hrho_nn : 0 ≤ G.convexAdjSpectralRadius α :=
      (by positivity : 0 ≤ α * ((n : ℝ) / 2)).trans hrho_half
    have hprod1 : (α * ((n : ℝ) / 2)) * (α * (Real.sqrt (n : ℝ) / (2 * ((k : ℝ) + 1)))) ≤
        G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree v : ℝ)) :=
      mul_le_mul hrho_half hgap (by positivity) hrho_nn
    have hprod1_nn :
        0 ≤ G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree v : ℝ)) :=
      mul_nonneg hrho_nn
        ((by positivity : 0 ≤ α * (Real.sqrt (n : ℝ) / (2 * ((k : ℝ) + 1)))).trans hgap)
    have hprod2 : (α * ((n : ℝ) / 2)) * (α * (Real.sqrt (n : ℝ) / (2 * ((k : ℝ) + 1)))) * σ ≤
        G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree v : ℝ)) * x v :=
      mul_le_mul hprod1 hxv.le hσ.le hprod1_nn
    refine (le_of_eq ?_).trans hprod2
    field_simp [hk1_pos.ne']; ring
  have hcontra : (1 - α) * (3 * c + 1) <
      (α ^ 2 * σ / (4 * ((k : ℝ) + 1))) * Real.sqrt (n : ℝ) := by
    have hc1 : 0 < α ^ 2 * σ / (4 * ((k : ℝ) + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsqrt_B₂ hc1.le
    dsimp only [B₂] at hmul
    have hsimp : (α ^ 2 * σ / (4 * ((k : ℝ) + 1))) *
        (4 * ((k : ℝ) + 1) * (1 - α) * (3 * c + 1) / (α ^ 2 * σ)) =
        (1 - α) * (3 * c + 1) := by
      have ha2s : α ^ 2 * σ ≠ 0 := by positivity
      field_simp [ha2s, hk1_pos.ne']
    linarith
  nlinarith

/-! ### 6. Lemma 3.7: Containment in `K_{k + 1, ∞}` and `K_{k + 1, m}` -/

/-- **Lemma 3.7 (`\label{size of color class of F}`)** (`main2.tex`, lines 686–692): under
Theorem 1.5's `SPEX` hypothesis (`1 ≤ k`), `K_{k + 1, ∞}` is not `ℱ`-free, and consequently some
`F' ∈ ℱ` embeds into `K_{k + 1, m}` for some `m ≥ 1`. -/
theorem not_familyFree_completeBipartite_infinite_of_spex_hyp {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ) ∧
      ∃ F' ∈ ℱ, ∃ m : ℕ, 1 ≤ m ∧ F'.2 ⊑ completeBipartiteGraph (Fin (k + 1)) (Fin m) := by
  have hnot : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ) := fun hfree_inf ↦ by
    classical
    obtain ⟨N, hN_k, hlem33⟩ := adjSpectralRadius_le_sqrt_add_of_spex_hyp.{0} hk hSPEX
    let n : ℕ := max N (6 * k ^ 3 + 2 * k ^ 2 + 3 * k + 3)
    have hn_N : N ≤ n := le_max_left _ _
    have hn_poly : 6 * k ^ 3 + 2 * k ^ 2 + 3 * k + 3 ≤ n := le_max_right _ _
    have hkn1 : k + 1 ≤ n := by omega
    let B := completeBipartiteGraph (Fin (k + 1)) (Fin (n - (k + 1)))
    have hB_card : Fintype.card (Fin (k + 1) ⊕ Fin (n - (k + 1))) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    have hB_sub : B ⊑ completeBipartiteGraph (Fin (k + 1)) ℕ :=
      ⟨⟨⟨Sum.map id Fin.val, fun {x y} hxy ↦ by
          rcases x with a | b <;> rcases y with a' | b' <;> simp_all [B]⟩,
        Function.injective_id.sumMap Fin.val_injective⟩⟩
    have hB_free : FamilyFree ℱ B := fun F hF ⟨f⟩ ↦ hfree_inf F hF ⟨hB_sub.some.comp f⟩
    have hle := hlem33 B (by rw [hB_card]; exact hn_N) hB_free
    rw [hB_card, adjSpectralRadius_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn1, Nat.cast_add, Nat.cast_one] at hle
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
    have hkn1_nn : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((n : ℝ) - ((k : ℝ) + 1)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hkn1))
    have hsq_le : ((k : ℝ) + 1) * ((n : ℝ) - ((k : ℝ) + 1)) ≤
        (Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) + (k : ℝ)) ^ 2 := by
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [Real.mul_self_sqrt hkn1_nn, ← sq] at h1
    have hsqrt_prod : Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) =
        Real.sqrt (k : ℝ) * Real.sqrt ((n : ℝ) - (k : ℝ)) := Real.sqrt_mul hk_nn _
    have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nn
    have hsq_nk : Real.sqrt ((n : ℝ) - (k : ℝ)) ^ 2 = (n : ℝ) - (k : ℝ) := Real.sq_sqrt hnk_nn
    have hamgm : 0 ≤ (2 * (k : ℝ) * Real.sqrt (k : ℝ) -
        (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) - (k : ℝ))) ^ 2 := sq_nonneg _
    have hn_poly_r : 6 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 ≤ (n : ℝ) := by
      exact_mod_cast hn_poly
    rw [hsqrt_prod] at hsq_le
    nlinarith
  exact ⟨hnot, exists_isContained_completeBipartite_fin_of_not_familyFree_infinite hnot⟩

/-! ### 7. Common-Neighborhood Helpers and Lemmas 3.8–3.10 -/

/-- Common-neighborhood cardinality lower bound for a vertex subset `A` of minimum degree
`≥ |V| - t`. -/
theorem card_commonNeighbors_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (t : ℝ)
    (hdeg : ∀ v ∈ A, (Fintype.card V : ℝ) - t ≤ (G.degree v : ℝ)) :
    (Fintype.card V : ℝ) - (A.card : ℝ) * t ≤
      ((Finset.univ.filter fun u : V ↦ ∀ v ∈ A, G.Adj v u).card : ℝ) := by
  let R : Finset V := Finset.univ.filter fun u : V ↦ ∀ v ∈ A, G.Adj v u
  let bad : Finset V := Finset.univ \ R
  have hsub : bad ⊆ A.biUnion (fun v ↦ Finset.univ \ G.neighborFinset v) := fun u hu ↦ by
    have hnot : ¬ ∀ v ∈ A, G.Adj v u := fun h ↦
      (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ u, h⟩)
    push Not at hnot; obtain ⟨v, hvA, hnadj⟩ := hnot
    exact mem_biUnion.mpr ⟨v, hvA, mem_sdiff.mpr ⟨mem_univ u, fun hm ↦
      hnadj ((SimpleGraph.mem_neighborFinset G v u).mp hm)⟩⟩
  have hbad_le : (bad.card : ℝ) ≤ (A.card : ℝ) * t := by
    calc (bad.card : ℝ) ≤ ((A.biUnion fun v ↦ Finset.univ \ G.neighborFinset v).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ v ∈ A, ((Finset.univ \ G.neighborFinset v).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _v ∈ A, t := sum_le_sum fun v hv ↦ by
          have h1 : (Finset.univ \ G.neighborFinset v).card + G.degree v = Fintype.card V := by
            rw [← G.card_neighborFinset_eq_degree v, ← card_univ (α := V)]
            exact card_sdiff_add_card_eq_card (subset_univ _)
          have h1r : ((Finset.univ \ G.neighborFinset v).card : ℝ) + (G.degree v : ℝ) =
              (Fintype.card V : ℝ) := by exact_mod_cast h1
          linarith [hdeg v hv]
      _ = (A.card : ℝ) * t := by simp
  have hsum : (bad.card : ℝ) + (R.card : ℝ) = (Fintype.card V : ℝ) := by
    have h1 : bad.card + R.card = Fintype.card V := by
      rw [← card_univ (α := V)]; exact card_sdiff_add_card_eq_card (subset_univ R)
    exact_mod_cast h1
  linarith

/-- Embedding `completeBipartiteGraph (Fin r) (Fin m)` into `G` from disjoint completely adjacent
vertex sets `A` (`|A| = r`) and `B` (`m ≤ |B|`). -/
theorem completeBipartite_isContained_of_commonNeighbors {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {r m : ℕ} (hA : A.card = r) (hB : m ≤ B.card) (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    completeBipartiteGraph (Fin r) (Fin m) ⊑ G := by
  classical
  let eqvA : Fin r ≃ A := (A.equivFin.trans (finCongr hA)).symm
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq hB
  let eqvB : Fin m ≃ B' := (B'.equivFin.trans (finCongr hB'card)).symm
  let f : Fin r ⊕ Fin m → V := Sum.elim (fun i ↦ (eqvA i).1) (fun j ↦ (eqvB j).1)
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (eqvA.injective (Subtype.ext hxy))
    · have hmem : (eqvA i).1 ∈ B := by
        change (eqvA i).1 = (eqvB j').1 at hxy
        rw [hxy]; exact hB'sub (eqvB j').2
      exact (Finset.disjoint_left.mp hdisj (eqvA i).2 hmem).elim
    · have hmem : (eqvA i').1 ∈ B := by
        change (eqvB j).1 = (eqvA i').1 at hxy
        rw [← hxy]; exact hB'sub (eqvB j).2
      exact (Finset.disjoint_left.mp hdisj (eqvA i').2 hmem).elim
    · exact congrArg Sum.inr (eqvB.injective (Subtype.ext hxy))
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hfinj⟩⟩
  rcases x with i | j <;> rcases y with i' | j'
  · simp at hxy
  · exact hadj (eqvA i).1 (eqvA i).2 (eqvB j').1 (hB'sub (eqvB j').2)
  · exact (hadj (eqvA i').1 (eqvA i').2 (eqvB j).1 (hB'sub (eqvB j).2)).symm
  · simp at hxy

private lemma exists_spexAlpha_gap_lower {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ (N : ℕ) (C : ℝ), k ≤ N ∧ 0 < C ∧ ∀ n : ℕ, N ≤ n →
      (1 - α) * ((k : ℝ) - α) * (n : ℝ) - C ≤
        spexAlphaFamily n α ℱ * (spexAlphaFamily n α ℱ - α * ((n : ℝ) - 1)) := by
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (max_le_spexAlphaFamily_eventually hk hα0 hα1 hSPEX)
  let B : ℝ := 2 * (((k : ℝ) + 1 + α) / α) + 2
  obtain ⟨M, hM⟩ := exists_nat_ge B
  let C : ℝ := 4 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 2 + (1 - α) * ((k : ℝ) - α) + 1
  have hC_pos : 0 < C := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h1 : 0 < (1 - α) * ((k : ℝ) - α) := mul_pos (sub_pos.mpr hα1) (by linarith)
    dsimp only [C]; positivity
  refine ⟨max (max k 2) (max N₀ M), C, (le_max_left k 2).trans (le_max_left _ _), hC_pos,
    fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ M).trans ((le_max_right _ _).trans hn)
  have hn_M : M ≤ n := (le_max_right N₀ M).trans ((le_max_right _ _).trans hn)
  have hn_ge2 : 2 ≤ n := (le_max_right k 2).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_le : B ≤ (n : ℝ) := hM.trans (Nat.cast_le.mpr hn_M)
  have hden_ge : (1 / 2 : ℝ) * α ^ 3 * (n : ℝ) ≤
      α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ) := by
    have hmul : α ^ 2 * ((k : ℝ) + 1 + α) ≤ (1 / 2 : ℝ) * α ^ 3 * (n : ℝ) := by
      have h1 : 2 * (((k : ℝ) + 1 + α) / α) ≤ (n : ℝ) := by dsimp only [B] at hB_le; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * α ^ 3)
      have heq : (1 / 2 : ℝ) * α ^ 3 * (2 * (((k : ℝ) + 1 + α) / α)) =
          α ^ 2 * ((k : ℝ) + 1 + α) := by field_simp [hα0.ne']
      linarith
    linarith [show 0 ≤ α * (k : ℝ) by positivity]
  have herr_le : 2 * (k : ℝ) * ((k : ℝ) + 1) /
        (α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)) ≤
      4 * (k : ℝ) * ((k : ℝ) + 1) / (α ^ 3 * (n : ℝ)) :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) + 1))
      (by positivity : 0 < (1 / 2 : ℝ) * α ^ 3 * (n : ℝ)) hden_ge).trans_eq
      (by field_simp [hα0.ne', hn_pos.ne']; ring)
  set r := spexAlphaFamily n α ℱ
  have hr1 : α * ((n : ℝ) - 1) ≤ r := (le_max_right _ _).trans (hN₀ n hn_N₀)
  have hr2 : α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 -
      2 * (k : ℝ) * ((k : ℝ) + 1) /
        (α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)) ≤ r :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hN₀ n hn_N₀))
  have hdiff_ge : (1 - α) * ((k : ℝ) - α) / α - 4 * (k : ℝ) * ((k : ℝ) + 1) / (α ^ 3 * (n : ℝ)) ≤
      r - α * ((n : ℝ) - 1) := by
    have hid : α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 - α * ((n : ℝ) - 1) =
        (1 - α) * ((k : ℝ) - α) / α := by field_simp [hα0.ne']; ring
    linarith
  have hr_pos : 0 < α * ((n : ℝ) - 1) := by
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    nlinarith
  have hmul_le : α * ((n : ℝ) - 1) * ((1 - α) * ((k : ℝ) - α) / α -
      4 * (k : ℝ) * ((k : ℝ) + 1) / (α ^ 3 * (n : ℝ))) ≤ r * (r - α * ((n : ℝ) - 1)) := by
    by_cases hneg : 0 ≤ (1 - α) * ((k : ℝ) - α) / α -
        4 * (k : ℝ) * ((k : ℝ) + 1) / (α ^ 3 * (n : ℝ))
    · exact mul_le_mul hr1 hdiff_ge hneg (hr_pos.le.trans hr1)
    · exact (mul_nonpos_of_nonneg_of_nonpos hr_pos.le (not_le.mp hneg).le).trans
        (mul_nonneg (hr_pos.le.trans hr1) (sub_nonneg.mpr hr1))
  have hexpand : α * ((n : ℝ) - 1) * ((1 - α) * ((k : ℝ) - α) / α -
        4 * (k : ℝ) * ((k : ℝ) + 1) / (α ^ 3 * (n : ℝ))) =
      (1 - α) * ((k : ℝ) - α) * ((n : ℝ) - 1) -
        ((n : ℝ) - 1) / (n : ℝ) * (4 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 2) := by
    field_simp [hα0.ne', hn_pos.ne']
  have hterm_le : ((n : ℝ) - 1) / (n : ℝ) * (4 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 2) ≤
      4 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr (by linarith))
      (by positivity : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 2)
  dsimp only [C]; linarith

private lemma exists_local_edge_bound_ge_one.{u}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], FamilyFree ℱ G → ∀ v : V,
      2 * ((G.induce (G.neighborFinset v : Set V)).edgeFinset.card : ℝ) +
          ((G.interedges (G.neighborFinset v) (secondNeighborFinset G v)).card : ℝ) ≤
        3 * c * (Fintype.card V : ℝ) := by
  obtain ⟨c₀, _, hloc⟩ := exists_local_edge_bound_of_alpha_hyp.{u} hℱ
  refine ⟨max c₀ 1, le_max_right c₀ 1, fun G _ hG v ↦ ?_⟩
  exact ((hloc G hG v).1.trans (hloc G hG v).2).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left c₀ 1]) (Nat.cast_nonneg _))

private lemma split_sum_L_S {V : Type*} [Fintype V] [DecidableEq V] (L T : Finset V) (f : V → ℝ) :
    ∑ u ∈ T, f u = ∑ u ∈ L ∩ T, f u + ∑ u ∈ (Finset.univ \ L) ∩ T, f u := by
  rw [← sum_union (disjoint_left.mpr fun u h1 h2 ↦
    (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1)]
  congr 1; ext u; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto

private lemma sum_twoStep_S_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : Finset V} {z : V} (hzL : z ∈ L) {x : V → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hxS : ∀ u ∈ Finset.univ \ L, x u ≤ σ) :
    ∑ w ∈ G.neighborFinset z, ∑ u ∈ (Finset.univ \ L) ∩ G.neighborFinset w, x u ≤
      (2 * ((G.induce (G.neighborFinset z : Set V)).edgeFinset.card : ℝ) +
        ((G.interedges (G.neighborFinset z) (secondNeighborFinset G z)).card : ℝ)) * σ := by
  set S := Finset.univ \ L
  have hstep : ∀ w ∈ G.neighborFinset z,
      ((S ∩ G.neighborFinset w).card : ℝ) ≤ (G.degree w : ℝ) - 1 := fun w hw ↦ by
    have hz_nb : z ∈ G.neighborFinset w :=
      (SimpleGraph.mem_neighborFinset G w z).mpr ((SimpleGraph.mem_neighborFinset G z w).mp hw).symm
    have hsub : S ∩ G.neighborFinset w ⊆ (G.neighborFinset w).erase z := fun u hu ↦
      mem_erase.mpr ⟨fun huz ↦ (mem_sdiff.mp (mem_inter.mp hu).1).2 (huz ▸ hzL),
        (mem_inter.mp hu).2⟩
    have hcard : (S ∩ G.neighborFinset w).card + 1 ≤ G.degree w := by
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hz_nb, G.card_neighborFinset_eq_degree w] at h1
      have hpos : 1 ≤ G.degree w := by
        rw [← G.card_neighborFinset_eq_degree w]; exact card_pos.mpr ⟨z, hz_nb⟩
      omega
    have hr : ((S ∩ G.neighborFinset w).card : ℝ) + 1 ≤ (G.degree w : ℝ) := by exact_mod_cast hcard
    linarith
  calc ∑ w ∈ G.neighborFinset z, ∑ u ∈ S ∩ G.neighborFinset w, x u
      ≤ ∑ w ∈ G.neighborFinset z, ∑ _u ∈ S ∩ G.neighborFinset w, σ :=
        sum_le_sum fun w _ ↦ sum_le_sum fun u hu ↦ hxS u (mem_inter.mp hu).1
    _ = (∑ w ∈ G.neighborFinset z, ((S ∩ G.neighborFinset w).card : ℝ)) * σ := by simp [sum_mul]
    _ ≤ (∑ w ∈ G.neighborFinset z, ((G.degree w : ℝ) - 1)) * σ :=
        mul_le_mul_of_nonneg_right (sum_le_sum hstep) hσ
    _ = (2 * ((G.induce (G.neighborFinset z : Set V)).edgeFinset.card : ℝ) +
          ((G.interedges (G.neighborFinset z) (secondNeighborFinset G z)).card : ℝ)) * σ := by
        have hsum : (∑ w ∈ G.neighborFinset z, (G.degree w : ℝ)) =
            (G.degree z : ℝ) + 2 * ((G.induce (G.neighborFinset z : Set V)).edgeFinset.card : ℝ) +
              ((G.interedges (G.neighborFinset z) (secondNeighborFinset G z)).card : ℝ) := by
          exact_mod_cast sum_degree_neighborFinset_eq G z
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
          G.card_neighborFinset_eq_degree z, hsum]; ring

private lemma quad_step_upper_of_bounds {r α d a₁ a₂ b₁ b₂ u₁ u₂ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsq : r ^ 2 = α * d * r + α * (1 - α) * (a₁ + a₂) + (1 - α) ^ 2 * (b₁ + b₂))
    (ha : a₁ + a₂ ≤ u₁) (hb : b₁ + b₂ ≤ u₂) :
    r * (r - α * d) ≤ α * (1 - α) * u₁ + (1 - α) ^ 2 * u₂ := by
  have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg hα0 (sub_nonneg.mpr hα1))
  have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg (1 - α))
  linarith [show r * (r - α * d) = r ^ 2 - α * d * r by ring]

/-- **Lemma 3.8 (`\label{exact size of L}`)** (`main2.tex`, lines 694–720): there exists `c ≥ 1`
such that for any `σ > 0` with `3 c σ < 1 - α`, for `n = |V|` sufficiently large, every
`G ∈ SPEX_α(n, ℱ)` with max-`1`-normalized Perron vector `(x, z)` satisfies
`(univ.filter fun u ↦ σ < x u).card = k`. -/
theorem exists_card_filter_gt_eq_k.{u} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {σ : ℝ}, 0 < σ → 3 * c * σ < 1 - α →
      ∃ N : ℕ, k ≤ N ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (x : V → ℝ) (z : V),
        N ≤ Fintype.card V → IsGraphInSPEXAlpha α ℱ G →
        (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x →
        (Finset.univ.filter fun u : V ↦ σ < x u).card = k := by
  obtain ⟨c, hc_ge1, hloc⟩ := exists_local_edge_bound_ge_one.{u} hℱ
  obtain ⟨-, F', hF'_mem, m, -, hF'_sub⟩ :=
    not_familyFree_completeBipartite_infinite_of_spex_hyp hk hSPEX
  obtain ⟨N_gap, C_gap, hN_gap_k, _, hgap⟩ := exists_spexAlpha_gap_lower hk hα0 hα1 hSPEX
  refine ⟨c, hc_ge1, fun {σ} hσ h3cσ ↦ ?_⟩
  obtain ⟨N_deg, _, hdeg⟩ := exists_degree_ge_of_gt_threshold.{u} hk hα0 hα1 hσ hℱ hSPEX
  have hδ_pos : 0 < (1 - α) * (1 - α - 3 * c * σ) :=
    mul_pos (sub_pos.mpr hα1) (sub_pos.mpr h3cσ)
  let B_hi : ℝ := ((k : ℝ) + 1 + (m : ℝ) + 2) ^ 2
  let B_lo : ℝ := (C_gap + 1) / ((1 - α) * (1 - α - 3 * c * σ)) + 1
  obtain ⟨M, hM⟩ := exists_nat_ge (max B_hi B_lo)
  refine ⟨max (max N_gap N_deg) M, hN_gap_k.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun {V} _ _ G _ x z hn hG hx_nn hx_le1 hxz heig ↦ ?_⟩
  set n : ℕ := Fintype.card V
  set L : Finset V := Finset.univ.filter fun u : V ↦ σ < x u
  set S : Finset V := Finset.univ \ L
  have hn_gap : N_gap ≤ n := (le_max_left N_gap N_deg).trans ((le_max_left _ _).trans hn)
  have hn_deg : N_deg ≤ n := (le_max_right N_gap N_deg).trans ((le_max_left _ _).trans hn)
  have hn_M : M ≤ n := (le_max_right _ _).trans hn
  have hG_free : FamilyFree ℱ G := (isGraphInSPEXAlpha_iff.mp hG).1
  have hL_deg := hdeg G x hn_deg hG hx_nn hx_le1 heig
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hσ_lt1 : σ < 1 := by nlinarith
  have hzL : z ∈ L := mem_filter.mpr ⟨mem_univ z, by linarith⟩
  have hL_le : L.card ≤ k := by
    by_contra! hgt
    obtain ⟨L', hL'sub, hL'card⟩ := exists_subset_card_eq hgt
    have hn_div : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
    have hdeg_sub : ∀ v ∈ L', (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) ≤ (G.degree v : ℝ) := by
      intro v hv; have h1 := hL_deg v (hL'sub hv)
      have h2 : (1 - 1 / (((k : ℝ) + 1) * Real.sqrt (n : ℝ))) * (n : ℝ) =
          (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) := by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, mul_comm ((k : ℝ) + 1),
          ← div_div, hn_div]
      linarith
    have hR := card_commonNeighbors_ge G L' (Real.sqrt (n : ℝ) / ((k : ℝ) + 1)) hdeg_sub
    let R' : Finset V := Finset.univ.filter fun u : V ↦ ∀ v ∈ L', G.Adj v u
    have hdisj : Disjoint L' R' := disjoint_left.mpr fun v hvL' hvR' ↦
      G.loopless.irrefl v ((mem_filter.mp hvR').2 v hvL')
    have hR'_card : m ≤ R'.card := by
      have h1 : (n : ℝ) - Real.sqrt (n : ℝ) ≤ (R'.card : ℝ) := by
        rw [hL'card, Nat.cast_succ] at hR
        rw [mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) ≠ 0)] at hR; exact hR
      have hsq : ((k : ℝ) + 1 + (m : ℝ) + 2) ≤ Real.sqrt (n : ℝ) :=
        (Real.le_sqrt (by positivity) hn_pos.le).mpr
          ((le_max_left _ _).trans (hM.trans (Nat.cast_le.mpr hn_M)))
      have hsq2 := Real.sq_sqrt hn_pos.le
      exact_mod_cast (by nlinarith : (m : ℝ) ≤ (n : ℝ) - Real.sqrt (n : ℝ)).trans h1
    exact hG_free F' hF'_mem (hF'_sub.trans (completeBipartite_isContained_of_commonNeighbors
      hL'card hR'_card hdisj fun a ha b hb ↦ (mem_filter.mp hb).2 a ha))
  have hL_ge : k ≤ L.card := by
    by_contra! hlt
    have hL_pos : 1 ≤ L.card := card_pos.mpr ⟨z, hzL⟩
    have hk2 : 2 ≤ k := by omega
    have hL1_card : (L ∩ G.neighborFinset z).card ≤ k - 2 := by
      have hsub : L ∩ G.neighborFinset z ⊆ L.erase z := fun u hu ↦
        mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G z u).mp (mem_inter.mp hu).2).ne.symm,
          (mem_inter.mp hu).1⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem hzL] at h1; omega
    have hxS : ∀ u ∈ S, x u ≤ σ := fun u hu ↦ not_lt.mp fun h ↦
      (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ u, h⟩)
    have hloc_z := hloc G hG_free z
    have hdeg_sum_z : ∑ u ∈ G.neighborFinset z, (G.degree u : ℝ) ≤
        (G.degree z : ℝ) + 3 * c * (n : ℝ) := by
      have h1r : (∑ u ∈ G.neighborFinset z, (G.degree u : ℝ)) =
          (G.degree z : ℝ) + 2 * ((G.induce (G.neighborFinset z : Set V)).edgeFinset.card : ℝ) +
            ((G.interedges (G.neighborFinset z) (secondNeighborFinset G z)).card : ℝ) := by
        exact_mod_cast sum_degree_neighborFinset_eq G z
      linarith
    have hS1 : ∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ) * x u ≤
        ((G.degree z : ℝ) + 3 * c * (n : ℝ)) * σ := by
      calc ∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ) * x u
          ≤ ∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ) * σ := sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (hxS u (mem_inter.mp hu).1) (Nat.cast_nonneg _)
        _ = (∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ)) * σ := (sum_mul _ _ _).symm
        _ ≤ (∑ u ∈ G.neighborFinset z, (G.degree u : ℝ)) * σ := mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ Nat.cast_nonneg _) hσ.le
        _ ≤ ((G.degree z : ℝ) + 3 * c * (n : ℝ)) * σ := mul_le_mul_of_nonneg_right hdeg_sum_z hσ.le
    have hL1 : ∑ u ∈ L ∩ G.neighborFinset z, (G.degree u : ℝ) * x u ≤ ((k : ℝ) - 2) * (n : ℝ) := by
      calc ∑ u ∈ L ∩ G.neighborFinset z, (G.degree u : ℝ) * x u
          ≤ ∑ _u ∈ L ∩ G.neighborFinset z, (n : ℝ) := sum_le_sum fun u _ ↦ by
            have hd : (G.degree u : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (G.degree_lt_card_verts u).le
            nlinarith [hx_le1 u, Nat.cast_nonneg (α := ℝ) (G.degree u)]
        _ = ((L ∩ G.neighborFinset z).card : ℝ) * (n : ℝ) := by simp
        _ ≤ ((k - 2 : ℕ) : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL1_card) hn_pos.le
        _ = ((k : ℝ) - 2) * (n : ℝ) := by rw [Nat.cast_sub hk2, Nat.cast_ofNat]
    have hL2 : ∑ w ∈ G.neighborFinset z, ∑ u ∈ L ∩ G.neighborFinset w, x u ≤
        ((k : ℝ) - 1) * (n : ℝ) := by
      calc ∑ w ∈ G.neighborFinset z, ∑ u ∈ L ∩ G.neighborFinset w, x u
          ≤ ∑ _w ∈ G.neighborFinset z, ((k : ℝ) - 1) := sum_le_sum fun w _ ↦ by
            calc ∑ u ∈ L ∩ G.neighborFinset w, x u
                ≤ ∑ _u ∈ L ∩ G.neighborFinset w, (1 : ℝ) := sum_le_sum fun u _ ↦ hx_le1 u
              _ = ((L ∩ G.neighborFinset w).card : ℝ) := by simp
              _ ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr
                  ((card_le_card inter_subset_left).trans (by omega))
              _ = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
        _ = (G.degree z : ℝ) * ((k : ℝ) - 1) := by
            rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
        _ ≤ (n : ℝ) * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (G.degree_lt_card_verts z).le)
            (by have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                linarith)
        _ = ((k : ℝ) - 1) * (n : ℝ) := mul_comm _ _
    have hS2 : ∑ w ∈ G.neighborFinset z, ∑ u ∈ S ∩ G.neighborFinset w, x u ≤
        3 * c * (n : ℝ) * σ :=
      (sum_twoStep_S_le G hzL hσ.le hxS).trans (mul_le_mul_of_nonneg_right hloc_z hσ.le)
    have hsq := convexAdjMatrix_mulVec_sq_apply heig z
    rw [hxz, mul_one, mul_one, split_sum_L_S L (G.neighborFinset z)] at hsq
    have hsq2 : ∑ w ∈ G.neighborFinset z, ∑ u ∈ G.neighborFinset w, x u =
        (∑ w ∈ G.neighborFinset z, ∑ u ∈ L ∩ G.neighborFinset w, x u) +
          ∑ w ∈ G.neighborFinset z, ∑ u ∈ S ∩ G.neighborFinset w, x u := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w _ ↦ split_sum_L_S L (G.neighborFinset w) x
    rw [hsq2] at hsq
    have hdeg_z_le : (G.degree z : ℝ) ≤ (n : ℝ) - 1 := by
      have : Nonempty V := ⟨z⟩
      have hr : (G.degree z : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast G.degree_lt_card_verts z
      linarith
    have hstep_ub := quad_step_upper_of_bounds hα0.le hα1.le hsq
      (add_le_add hL1 hS1) (add_le_add hL2 hS2)
    have hdz_le : (G.degree z : ℝ) * σ ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith : (G.degree z : ℝ) ≤ (n : ℝ)) hσ.le).trans
        (by simpa using mul_le_mul_of_nonneg_left hσ_lt1.le hn_pos.le)
    have hub : G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree z : ℝ)) ≤
        (1 - α) * ((k : ℝ) - 1 + 3 * c * σ) * (n : ℝ) := by
      have hpoly : α * (1 - α) * (((k : ℝ) - 2) * (n : ℝ) +
              ((G.degree z : ℝ) + 3 * c * (n : ℝ)) * σ) +
            (1 - α) ^ 2 * (((k : ℝ) - 1) * (n : ℝ) + 3 * c * (n : ℝ) * σ) ≤
          (1 - α) * ((k : ℝ) - 1 + 3 * c * σ) * (n : ℝ) := by
        have hdiff : (1 - α) * ((k : ℝ) - 1 + 3 * c * σ) * (n : ℝ) -
            (α * (1 - α) * (((k : ℝ) - 2) * (n : ℝ) + ((G.degree z : ℝ) + 3 * c * (n : ℝ)) * σ) +
              (1 - α) ^ 2 * (((k : ℝ) - 1) * (n : ℝ) + 3 * c * (n : ℝ) * σ)) =
            α * (1 - α) * ((n : ℝ) - (G.degree z : ℝ) * σ) := by ring
        have hnn : 0 ≤ α * (1 - α) * ((n : ℝ) - (G.degree z : ℝ) * σ) :=
          mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)) (sub_nonneg.mpr hdz_le)
        linarith
      exact hstep_ub.trans hpoly
    have hlb : (1 - α) * ((k : ℝ) - α) * (n : ℝ) - C_gap ≤
        G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree z : ℝ)) := by
      have hrho_eq : G.convexAdjSpectralRadius α = spexAlphaFamily n α ℱ :=
        (isGraphInSPEXAlpha_iff.mp hG).2
      have h1 := hgap n hn_gap; rw [← hrho_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (G.convexAdjSpectralRadius_nonneg α))
    have hn_B_lo : B_lo ≤ (n : ℝ) := (le_max_right _ _).trans (hM.trans (Nat.cast_le.mpr hn_M))
    have hmul_gap : C_gap + 1 ≤ ((1 - α) * (1 - α - 3 * c * σ)) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (by dsimp only [B_lo] at hn_B_lo; linarith :
        (C_gap + 1) / ((1 - α) * (1 - α - 3 * c * σ)) ≤ (n : ℝ)) hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at h1
    have hgap_eq : (1 - α) * ((k : ℝ) - α) * (n : ℝ) -
        (1 - α) * ((k : ℝ) - 1 + 3 * c * σ) * (n : ℝ) =
        ((1 - α) * (1 - α - 3 * c * σ)) * (n : ℝ) := by ring
    linarith
  exact le_antisymm hL_le hL_ge

/-- **Lemma 3.9 (`\label{Perron entries of L}`)** (`main2.tex`, lines 724–740): when `0 < σ`
satisfies `3 c σ < 1 - α` and `(3 c + 1) σ < α (1 - α)`, for `n = |V|` sufficiently large every
`v ∈ L` satisfies `1 - α ≤ x v`. -/
theorem exists_one_sub_alpha_le_of_gt_threshold.{u} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {σ : ℝ}, 0 < σ → 3 * c * σ < 1 - α →
      (3 * c + 1) * σ < α * (1 - α) →
      ∃ N : ℕ, k ≤ N ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (x : V → ℝ) (z : V),
        N ≤ Fintype.card V → IsGraphInSPEXAlpha α ℱ G →
        (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
        G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x →
        ∀ v ∈ Finset.univ.filter (fun u : V ↦ σ < x u), 1 - α ≤ x v := by
  obtain ⟨c₁, hc₁, hloc⟩ := exists_local_edge_bound_ge_one.{u} hℱ
  obtain ⟨c₂, _, hlem38⟩ := exists_card_filter_gt_eq_k.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨N_gap, C_gap, hN_gap_k, _, hgap⟩ := exists_spexAlpha_gap_lower hk hα0 hα1 hSPEX
  let c : ℝ := max c₁ c₂
  refine ⟨c, hc₁.trans (le_max_left _ _), fun {σ} hσ h3cσ h3c1σ ↦ ?_⟩
  have h3c₂σ : 3 * c₂ * σ < 1 - α := by have : c₂ ≤ c := le_max_right _ _; nlinarith
  obtain ⟨N₃₈, _, hcardL⟩ := hlem38 hσ h3c₂σ
  have hδ_pos : 0 < (1 - α) * (α * (1 - α) - (3 * c + 1) * σ) :=
    mul_pos (sub_pos.mpr hα1) (sub_pos.mpr h3c1σ)
  obtain ⟨M, hM⟩ := exists_nat_ge ((C_gap + 1) / ((1 - α) * (α * (1 - α) - (3 * c + 1) * σ)) + 1)
  refine ⟨max (max N_gap N₃₈) M, hN_gap_k.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun {V} _ _ G _ x z hn hG hx_nn hx_le1 hxz heig v hvL ↦ ?_⟩
  by_contra! hxv_lt
  set n : ℕ := Fintype.card V
  set L : Finset V := Finset.univ.filter fun u : V ↦ σ < x u
  set S : Finset V := Finset.univ \ L
  have hn_gap : N_gap ≤ n := (le_max_left N_gap N₃₈).trans ((le_max_left _ _).trans hn)
  have hn_38 : N₃₈ ≤ n := (le_max_right N_gap N₃₈).trans ((le_max_left _ _).trans hn)
  have hn_M : M ≤ n := (le_max_right _ _).trans hn
  have hG_free : FamilyFree ℱ G := (isGraphInSPEXAlpha_iff.mp hG).1
  have hL_card : L.card = k := hcardL G x z hn_38 hG hx_nn hx_le1 hxz heig
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_lt1 : σ < 1 := by have : 1 ≤ c := hc₁.trans (le_max_left _ _); nlinarith
  have hzL : z ∈ L := mem_filter.mpr ⟨mem_univ z, by linarith⟩
  have hxS : ∀ u ∈ S, x u ≤ σ := fun u hu ↦ not_lt.mp fun h ↦
    (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ u, h⟩)
  have hloc_z : 2 * ((G.induce (G.neighborFinset z : Set V)).edgeFinset.card : ℝ) +
      ((G.interedges (G.neighborFinset z) (secondNeighborFinset G z)).card : ℝ) ≤
      3 * c * (n : ℝ) :=
    (hloc G hG_free z).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left c₁ c₂]) hn_pos.le)
  have hdeg_z_le : (G.degree z : ℝ) ≤ (n : ℝ) - 1 := by
    have : Nonempty V := ⟨z⟩
    have hr : (G.degree z : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast G.degree_lt_card_verts z
    linarith
  have hL1_card : (L ∩ G.neighborFinset z).card ≤ k - 1 := by
    have hsub : L ∩ G.neighborFinset z ⊆ L.erase z := fun u hu ↦
      mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G z u).mp (mem_inter.mp hu).2).ne.symm,
        (mem_inter.mp hu).1⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hzL, hL_card] at h1; exact h1
  have hL1 : ∑ u ∈ L ∩ G.neighborFinset z, (G.degree u : ℝ) * x u ≤ ((k : ℝ) - 1) * (n : ℝ) := by
    calc ∑ u ∈ L ∩ G.neighborFinset z, (G.degree u : ℝ) * x u
        ≤ ∑ _u ∈ L ∩ G.neighborFinset z, (n : ℝ) := sum_le_sum fun u _ ↦ by
          have hd : (G.degree u : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (G.degree_lt_card_verts u).le
          nlinarith [hx_le1 u, Nat.cast_nonneg (α := ℝ) (G.degree u)]
      _ = ((L ∩ G.neighborFinset z).card : ℝ) * (n : ℝ) := by simp
      _ ≤ ((k - 1 : ℕ) : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL1_card) hn_pos.le
      _ = ((k : ℝ) - 1) * (n : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hS1 : ∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ) * x u ≤ (3 * c + 1) * σ * (n : ℝ) := by
    have hdeg_sum_z : ∑ u ∈ G.neighborFinset z, (G.degree u : ℝ) ≤ (3 * c + 1) * (n : ℝ) := by
      have h1r : (∑ u ∈ G.neighborFinset z, (G.degree u : ℝ)) =
          (G.degree z : ℝ) + 2 * ((G.induce (G.neighborFinset z : Set V)).edgeFinset.card : ℝ) +
            ((G.interedges (G.neighborFinset z) (secondNeighborFinset G z)).card : ℝ) := by
        exact_mod_cast sum_degree_neighborFinset_eq G z
      linarith
    calc ∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ) * x u
        ≤ ∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ) * σ := sum_le_sum fun u hu ↦
          mul_le_mul_of_nonneg_left (hxS u (mem_inter.mp hu).1) (Nat.cast_nonneg _)
      _ = (∑ u ∈ S ∩ G.neighborFinset z, (G.degree u : ℝ)) * σ := (sum_mul _ _ _).symm
      _ ≤ (∑ u ∈ G.neighborFinset z, (G.degree u : ℝ)) * σ := mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ Nat.cast_nonneg _) hσ.le
      _ ≤ (3 * c + 1) * (n : ℝ) * σ := mul_le_mul_of_nonneg_right hdeg_sum_z hσ.le
      _ = (3 * c + 1) * σ * (n : ℝ) := by ring
  have hL_sum_le : ∑ u ∈ L, x u ≤ (k : ℝ) - α := by
    rw [← add_sum_erase _ _ hvL]
    have hrest : ∑ u ∈ L.erase v, x u ≤ (k : ℝ) - 1 := by
      calc ∑ u ∈ L.erase v, x u ≤ ∑ _u ∈ L.erase v, (1 : ℝ) := sum_le_sum fun u _ ↦ hx_le1 u
        _ = ((L.erase v).card : ℝ) := by simp
        _ = (k : ℝ) - 1 := by rw [card_erase_of_mem hvL, hL_card, Nat.cast_sub hk, Nat.cast_one]
    linarith
  have hL2 : ∑ w ∈ G.neighborFinset z, ∑ u ∈ L ∩ G.neighborFinset w, x u ≤
      ((k : ℝ) - α) * (n : ℝ) := by
    have hka_nn : 0 ≤ (k : ℝ) - α := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
    calc ∑ w ∈ G.neighborFinset z, ∑ u ∈ L ∩ G.neighborFinset w, x u
        ≤ ∑ _w ∈ G.neighborFinset z, ((k : ℝ) - α) := sum_le_sum fun w _ ↦
          (sum_le_sum_of_subset_of_nonneg inter_subset_left fun u _ _ ↦ hx_nn u).trans hL_sum_le
      _ = (G.degree z : ℝ) * ((k : ℝ) - α) := by
          rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ (n : ℝ) * ((k : ℝ) - α) := mul_le_mul_of_nonneg_right (by linarith) hka_nn
      _ = ((k : ℝ) - α) * (n : ℝ) := mul_comm _ _
  have hS2 : ∑ w ∈ G.neighborFinset z, ∑ u ∈ S ∩ G.neighborFinset w, x u ≤
      (3 * c + 1) * σ * (n : ℝ) := by
    have h1 := (sum_twoStep_S_le G hzL hσ.le hxS).trans (mul_le_mul_of_nonneg_right hloc_z hσ.le)
    nlinarith
  have hsq := convexAdjMatrix_mulVec_sq_apply heig z
  rw [hxz, mul_one, mul_one, split_sum_L_S L (G.neighborFinset z)] at hsq
  have hsq2 : ∑ w ∈ G.neighborFinset z, ∑ u ∈ G.neighborFinset w, x u =
      (∑ w ∈ G.neighborFinset z, ∑ u ∈ L ∩ G.neighborFinset w, x u) +
        ∑ w ∈ G.neighborFinset z, ∑ u ∈ S ∩ G.neighborFinset w, x u := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun w _ ↦ split_sum_L_S L (G.neighborFinset w) x
  rw [hsq2] at hsq
  have hstep_ub := quad_step_upper_of_bounds hα0.le hα1.le hsq
    (add_le_add hL1 hS1) (add_le_add hL2 hS2)
  have hub : G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree z : ℝ)) ≤
      (α * ((k : ℝ) - 1) + (1 - α) * ((k : ℝ) - α) + (3 * c + 1) * σ) * (1 - α) * (n : ℝ) := by
    have heq : α * (1 - α) * (((k : ℝ) - 1) * (n : ℝ) + (3 * c + 1) * σ * (n : ℝ)) +
          (1 - α) ^ 2 * (((k : ℝ) - α) * (n : ℝ) + (3 * c + 1) * σ * (n : ℝ)) =
        (α * ((k : ℝ) - 1) + (1 - α) * ((k : ℝ) - α) + (3 * c + 1) * σ) * (1 - α) * (n : ℝ) := by
      ring
    linarith
  have hlb : (1 - α) * ((k : ℝ) - α) * (n : ℝ) - C_gap ≤
      G.convexAdjSpectralRadius α * (G.convexAdjSpectralRadius α - α * (G.degree z : ℝ)) := by
    have hrho_eq : G.convexAdjSpectralRadius α = spexAlphaFamily n α ℱ :=
      (isGraphInSPEXAlpha_iff.mp hG).2
    have h1 := hgap n hn_gap; rw [← hrho_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (G.convexAdjSpectralRadius_nonneg α))
  have hmul_gap : C_gap + 1 ≤ ((1 - α) * (α * (1 - α) - (3 * c + 1) * σ)) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (by
      have hle : _ ≤ (n : ℝ) := hM.trans (Nat.cast_le.mpr hn_M); linarith :
      (C_gap + 1) / ((1 - α) * (α * (1 - α) - (3 * c + 1) * σ)) ≤ (n : ℝ)) hδ_pos.le
    rwa [mul_div_cancel₀ _ hδ_pos.ne'] at h1
  have hgap_eq : (1 - α) * ((k : ℝ) - α) * (n : ℝ) -
      (α * ((k : ℝ) - 1) + (1 - α) * ((k : ℝ) - α) + (3 * c + 1) * σ) * (1 - α) * (n : ℝ) =
      ((1 - α) * (α * (1 - α) - (3 * c + 1) * σ)) * (n : ℝ) := by ring
  linarith

/-- **Lemma 3.10 (`\label{alpha initial S eigenweight upper bound}`)** (`main2.tex`, lines 744–755):
there exists `C_S > 0` (explicitly `2 k / α`) such that for `n = |V|` sufficiently large, every
`v ∈ S = univ \ L` satisfies `x v ≤ C_S / n`. -/
theorem exists_eigenweight_le_div_of_le_threshold.{u} {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : (∃ F ∈ ℱ, F.2.IsBipartite ∧
        ∃ v₀ : Fin F.1, (F.2.induce ({v₀}ᶜ : Set (Fin F.1))).IsAcyclic) ∨
      ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))))
    (hSPEX :
      (∀ᶠ n in Filter.atTop,
        IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n in Filter.atTop, IsGraphInSPEX ℱ (joinTopEdgeBot k (n - k)))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {σ : ℝ}, 0 < σ → 3 * c * σ < 1 - α →
      ∃ (C_S : ℝ) (N : ℕ), 0 < C_S ∧ k ≤ N ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
          [DecidableRel G.Adj] (x : V → ℝ) (z : V),
          N ≤ Fintype.card V → IsGraphInSPEXAlpha α ℱ G →
          (∀ u, 0 ≤ x u) → (∀ u, x u ≤ 1) → x z = 1 →
          G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x →
          ∀ v ∈ Finset.univ \ (Finset.univ.filter fun u : V ↦ σ < x u),
            x v ≤ C_S / (Fintype.card V : ℝ) := by
  obtain ⟨c, hc_ge1, hlem38⟩ := exists_card_filter_gt_eq_k.{u} hk hα0 hα1 hℱ hSPEX
  obtain ⟨-, F', hF'_mem, m, _, hF'_sub⟩ :=
    not_familyFree_completeBipartite_infinite_of_spex_hyp hk hSPEX
  obtain ⟨N_spex, hN_spex⟩ :=
    Filter.eventually_atTop.mp (max_le_spexAlphaFamily_eventually hk hα0 hα1 hSPEX)
  refine ⟨c, hc_ge1, fun {σ} hσ h3cσ ↦ ?_⟩
  obtain ⟨N_deg, _, hdeg⟩ := exists_degree_ge_of_gt_threshold.{u} hk hα0 hα1 hσ hℱ hSPEX
  obtain ⟨N₃₈, _, hcardL⟩ := hlem38 hσ h3cσ
  let C_S : ℝ := 2 * (k : ℝ) / α
  have hCS_pos : 0 < C_S := by dsimp only [C_S]; positivity
  let B : ℝ := (2 * ((m : ℝ) + α + 1) / α) ^ 2 + 4
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine ⟨C_S, max (max (max k 2) N_spex) (max (max N_deg N₃₈) M), hCS_pos,
    (le_max_left k 2).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun {V} _ _ G _ x z hn hG hx_nn hx_le1 hxz heig v hvS ↦ ?_⟩
  set n : ℕ := Fintype.card V
  set L : Finset V := Finset.univ.filter fun u : V ↦ σ < x u
  set S : Finset V := Finset.univ \ L
  set R : Finset V := Finset.univ.filter fun u : V ↦ ∀ w ∈ L, G.Adj w u
  set E : Finset V := S \ R
  have hn_spex : N_spex ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_deg : N_deg ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_38 : N₃₈ ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_M : M ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hG_free : FamilyFree ℱ G := (isGraphInSPEXAlpha_iff.mp hG).1
  have hL_card : L.card = k := hcardL G x z hn_38 hG hx_nn hx_le1 hxz heig
  have hL_deg := hdeg G x hn_deg hG hx_nn hx_le1 heig
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hR_sub_S : R ⊆ S := fun u hu ↦ mem_sdiff.mpr ⟨mem_univ u, fun huL ↦
    G.loopless.irrefl u ((mem_filter.mp hu).2 u huL)⟩
  have hE_le : (E.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hn_div : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
    have hdeg_sub : ∀ w ∈ L, (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) ≤ (G.degree w : ℝ) := by
      intro w hw; have h1 := hL_deg w hw
      have h2 : (1 - 1 / (((k : ℝ) + 1) * Real.sqrt (n : ℝ))) * (n : ℝ) =
          (n : ℝ) - Real.sqrt (n : ℝ) / ((k : ℝ) + 1) := by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, mul_comm ((k : ℝ) + 1),
          ← div_div, hn_div]
      linarith
    have hR := card_commonNeighbors_ge G L (Real.sqrt (n : ℝ) / ((k : ℝ) + 1)) hdeg_sub
    rw [hL_card] at hR
    have hk_le : (k : ℝ) * (Real.sqrt (n : ℝ) / ((k : ℝ) + 1)) ≤ Real.sqrt (n : ℝ) := by
      rw [mul_div_assoc', mul_comm (k : ℝ), mul_div_assoc]
      simpa using mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
        hsqrt_pos.le
    have hES : E.card + R.card = S.card := card_sdiff_add_card_eq_card hR_sub_S
    have hES_r : (E.card : ℝ) + (R.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (hES.trans_le (card_le_univ S))
    linarith
  have hS_ne : S.Nonempty := ⟨v, hvS⟩
  obtain ⟨v₀, hv₀S, hv₀_max⟩ := exists_max_image S x hS_ne
  have hdR_lt : (G.neighborFinset v₀ ∩ R).card < m := by
    by_contra! hm_le
    have hv₀_notL : v₀ ∉ L := (mem_sdiff.mp hv₀S).2
    have hA_card : (insert v₀ L).card = k + 1 := by rw [card_insert_of_notMem hv₀_notL, hL_card]
    have hdisj : Disjoint (insert v₀ L) (G.neighborFinset v₀ ∩ R) :=
      disjoint_left.mpr fun u huA huB ↦ by
        rcases mem_insert.mp huA with rfl | huL
        · exact G.notMem_neighborFinset_self u (mem_inter.mp huB).1
        · exact (mem_sdiff.mp (hR_sub_S (mem_inter.mp huB).2)).2 huL
    have hadj : ∀ a ∈ insert v₀ L, ∀ b ∈ G.neighborFinset v₀ ∩ R, G.Adj a b := fun a ha b hb ↦ by
      rcases mem_insert.mp ha with rfl | haL
      · exact (SimpleGraph.mem_neighborFinset G a b).mp (mem_inter.mp hb).1
      · exact (mem_filter.mp (mem_inter.mp hb).2).2 a haL
    exact hG_free F' hF'_mem (hF'_sub.trans
      (completeBipartite_isContained_of_commonNeighbors hA_card hm_le hdisj hadj))
  have hSnb_le : ((S ∩ G.neighborFinset v₀).card : ℝ) ≤ (m : ℝ) + Real.sqrt (n : ℝ) := by
    have hsub : S ∩ G.neighborFinset v₀ ⊆ (G.neighborFinset v₀ ∩ R) ∪ E := fun u hu ↦ by
      by_cases huR : u ∈ R
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hu).2, huR⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hu).1, huR⟩)
    have hc : (S ∩ G.neighborFinset v₀).card ≤ (G.neighborFinset v₀ ∩ R).card + E.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hcr : ((S ∩ G.neighborFinset v₀).card : ℝ) ≤
        ((G.neighborFinset v₀ ∩ R).card : ℝ) + (E.card : ℝ) := by exact_mod_cast hc
    have hmr : ((G.neighborFinset v₀ ∩ R).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdR_lt.le
    linarith
  have hdeg_v₀ : (G.degree v₀ : ℝ) ≤ (k : ℝ) + (m : ℝ) + Real.sqrt (n : ℝ) := by
    have hsub : G.neighborFinset v₀ ⊆ L ∪ (S ∩ G.neighborFinset v₀) := fun u hu ↦ by
      by_cases huL : u ∈ L
      · exact mem_union_left _ huL
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huL⟩, hu⟩)
    have hc : G.degree v₀ ≤ L.card + (S ∩ G.neighborFinset v₀).card := by
      rw [← G.card_neighborFinset_eq_degree v₀]
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hcr : (G.degree v₀ : ℝ) ≤ (k : ℝ) + ((S ∩ G.neighborFinset v₀).card : ℝ) := by
      rw [hL_card] at hc; exact_mod_cast hc
    linarith
  have hrow := congrFun heig v₀
  rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    split_sum_L_S L (G.neighborFinset v₀)] at hrow
  have hL_nb : ∑ u ∈ L ∩ G.neighborFinset v₀, x u ≤ (k : ℝ) := by
    calc ∑ u ∈ L ∩ G.neighborFinset v₀, x u
        ≤ ∑ _u ∈ L ∩ G.neighborFinset v₀, (1 : ℝ) := sum_le_sum fun u _ ↦ hx_le1 u
      _ = ((L ∩ G.neighborFinset v₀).card : ℝ) := by simp
      _ ≤ (k : ℝ) := by rw [← hL_card]; exact_mod_cast card_le_card inter_subset_left
  have hS_nb : ∑ u ∈ S ∩ G.neighborFinset v₀, x u ≤ ((m : ℝ) + Real.sqrt (n : ℝ)) * x v₀ := by
    calc ∑ u ∈ S ∩ G.neighborFinset v₀, x u
        ≤ ∑ _u ∈ S ∩ G.neighborFinset v₀, x v₀ :=
          sum_le_sum fun u hu ↦ hv₀_max u (mem_inter.mp hu).1
      _ = ((S ∩ G.neighborFinset v₀).card : ℝ) * x v₀ := by simp
      _ ≤ ((m : ℝ) + Real.sqrt (n : ℝ)) * x v₀ := mul_le_mul_of_nonneg_right hSnb_le (hx_nn v₀)
  have hlin : (G.convexAdjSpectralRadius α - ((m : ℝ) + Real.sqrt (n : ℝ))) * x v₀ ≤ (k : ℝ) := by
    have h1 : α * (G.degree v₀ : ℝ) * x v₀ ≤
        α * ((k : ℝ) + (m : ℝ) + Real.sqrt (n : ℝ)) * x v₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_v₀ hα0.le) (hx_nn v₀)
    have h2 : α * (k : ℝ) * x v₀ ≤ α * (k : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left (hx_le1 v₀)
        (mul_nonneg hα0.le (Nat.cast_nonneg k))
    have h1ma : 0 ≤ 1 - α := by linarith
    have h3 : (1 - α) * (∑ u ∈ L ∩ G.neighborFinset v₀, x u +
          ∑ u ∈ S ∩ G.neighborFinset v₀, x u) ≤
        (1 - α) * ((k : ℝ) + ((m : ℝ) + Real.sqrt (n : ℝ)) * x v₀) :=
      mul_le_mul_of_nonneg_left (add_le_add hL_nb hS_nb) h1ma
    have hsum : α * ((k : ℝ) + (m : ℝ) + Real.sqrt (n : ℝ)) * x v₀ +
          (1 - α) * ((k : ℝ) + ((m : ℝ) + Real.sqrt (n : ℝ)) * x v₀) =
        α * (k : ℝ) * x v₀ + (1 - α) * (k : ℝ) + ((m : ℝ) + Real.sqrt (n : ℝ)) * x v₀ := by ring
    change α * (G.degree v₀ : ℝ) * x v₀ +
      (1 - α) * (∑ u ∈ L ∩ G.neighborFinset v₀, x u + ∑ u ∈ S ∩ G.neighborFinset v₀, x u) =
      G.convexAdjSpectralRadius α * x v₀ at hrow
    have h4 : G.convexAdjSpectralRadius α * x v₀ - ((m : ℝ) + Real.sqrt (n : ℝ)) * x v₀ =
        (G.convexAdjSpectralRadius α - ((m : ℝ) + Real.sqrt (n : ℝ))) * x v₀ := by ring
    linarith
  have hden_ge : (α / 2) * (n : ℝ) ≤
    G.convexAdjSpectralRadius α - ((m : ℝ) + Real.sqrt (n : ℝ)) := by
    have hrho_ge : α * ((n : ℝ) - 1) ≤ G.convexAdjSpectralRadius α := by
      rw [(isGraphInSPEXAlpha_iff.mp hG).2]; exact (le_max_right _ _).trans (hN_spex n hn_spex)
    have hsq : 2 * ((m : ℝ) + α + 1) / α ≤ Real.sqrt (n : ℝ) := by
      have hB_le : B ≤ (n : ℝ) := hM.trans (Nat.cast_le.mpr hn_M)
      exact (Real.le_sqrt (by positivity) hn_pos.le).mpr (by dsimp only [B] at hB_le; linarith)
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (α / 2) * Real.sqrt (n : ℝ))
    have hleft : (α / 2) * Real.sqrt (n : ℝ) * (2 * ((m : ℝ) + α + 1) / α) =
        ((m : ℝ) + α + 1) * Real.sqrt (n : ℝ) := by field_simp [hα0.ne']
    have hright : (α / 2) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (α / 2) * (n : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hB_le : B ≤ (n : ℝ) := hM.trans (Nat.cast_le.mpr hn_M)
      have h1 : (1 : ℝ) ^ 2 ≤ (n : ℝ) := by
        dsimp only [B] at hB_le; nlinarith [sq_nonneg (2 * ((m : ℝ) + α + 1) / α)]
      exact (Real.le_sqrt zero_le_one hn_pos.le).mpr h1
    nlinarith
  have hxv₀_le : x v₀ ≤ C_S / (n : ℝ) := by
    have hprod : (α / 2) * (n : ℝ) * x v₀ ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right hden_ge (hx_nn v₀)).trans hlin
    rw [le_div_iff₀ hn_pos]; dsimp only [C_S]
    have hmul := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hα0.le)
    field_simp [hα0.ne'] at hmul ⊢; linarith
  exact (hv₀_max v hvS).trans hxv₀_le

end Papers.arxiv_2401_07266
