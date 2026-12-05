module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10557.Defs
public import Papers.arxiv_2402_10557.DeterminantFormula
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Applications to $H$-Generalized Join of Graphs

Formalization of Section 4 (`\label{hgeneralizedjoin}`, `main.tex`
L1212–1464) of R. Ganeshbabu and G. Arunkumar, *"On the spectrum of generalized $H$-join
operation constrained by indexing maps -- I"* (`arXiv:2402.10557`).

## Source correspondence

* Subsection 4.1 (`\eqref{constohm}`, `\eqref{reducedcons}`, L1214–1237): `hGenJoin`,
  `genJoinIndexingOption`, `genJoinIndexingMap`, `hGenJoin_eq_hmJoin_option`,
  `hGenJoin_eq_hmJoin`, `hGenJoin_adjMatrix`.
* `(k, τ)`-regular sets & carried eigenvalues (`[cons]` Lem. 1, Cor. `\ref{reducedcons}`, `[cons]`
  Thm. 1, L1315–1352): `IsKTauRegularSet`, `adjMatrix_mulVec_charVec_of_isKTauRegularSet`,
  `isNonMain_iff_of_isKTauRegularSet`, `eigenvalueMultiplicity_hGenJoin_ge_of_ortho`,
  `mem_spectrumMultiset_hGenJoin_of_ortho`, `mem_spectrumMultiset_hGenJoin_of_isKTauRegularSet`.
* Subsection 4.2 (repaired `\eqref{obscons}`, `\eqref{Gamma}`, L1355–1400): `genJoinDegShift`,
  `hGenJoin_degree_eq`, `hGenJoin_degMatrix`, `genJoinLMatrix`, `genJoinCoupling`,
  `hGenJoin_universalAdjMatrix`, `genJoinTildeRat`, `hGenJoin_universal_ratFunc_det`,
  `genJoinLMatrixSqrt`.
* Subsection 4.3 (`\ref{maincorollary}`, repaired `\ref{cospcor}`, infinite families, L1401–1463):
  `scalarMainFunc_*`, `ratMainFunc_*`, `AreMatrixCospectral`, `hGenJoin_areCospectral_*`,
  `infinite_cospectral_family_of_hGenJoin`, `exists_infinite_noniso_cospectral_hGenJoin_family`.

## Formalization Notes

* L1336–1348 (`\eqref{reducedcons}`) and L1362–1367 omit `H.adjMatrix i j` on off-diagonal
  blocks `(i, j)` (and L1362–1367 omits `α` on `1_{S_i} 1_{S_j}ᵀ`).
* L1359–1367 (`\eqref{obscons}`): extra degree `w_i` applies only to `v ∈ S_i`
  (`δ • genJoinDegShift` rather than `δ w_i I_{n_i}`).
* L1378–1388 (`\eqref{Gamma}`): product runs over all `i : ι` (not `1 ≤ i ≤ k - 1`), diagonal
  block shift is `δ • genJoinDegShift`, and off-diagonal blocks carry `γ` and `α * H.adjMatrix i j`.
* L1440–1441 (`\ref{cospcor}`(3)–(4)): for `δ ≠ 0` and proper `S_i`, hypotheses apply to the
  shifted blocks `L(G_i) + D_i` and `U(G_i) + δ D_i`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_10557

private lemma blockDiag_mul_mul_transpose_apply {ι κ : Type*} {V W : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {R : Type*} [CommSemiring R] (E : ∀ k, Matrix (V k) κ R)
    (K : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) (F : ∀ k, Matrix (W k) κ R) (i j : ι) (u : V i)
    (v : W j) :
    (Matrix.blockDiagonal' E * K * (Matrix.blockDiagonal' F)ᵀ) ⟨i, u⟩ ⟨j, v⟩ =
      ∑ a : κ, ∑ b : κ, E i u a * K ⟨i, a⟩ ⟨j, b⟩ * F j v b := by
  have hrow (b : κ) :
      (Matrix.blockDiagonal' E * K) ⟨i, u⟩ ⟨j, b⟩ = ∑ a : κ, E i u a * K ⟨i, a⟩ ⟨j, b⟩ := by
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply_eq]
    · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j]
  · simp_rw [hrow, Matrix.transpose_apply, Matrix.blockDiagonal'_apply_eq, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.transpose_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ j) hm

/-! ### 1. Definition of $H$-generalized join and realization as $H_m$-join -/

section HGenJoin
variable {ι : Type*} {V : ι → Type*}

/-- The **$H$-generalized join** $\bigvee_{H, \mathcal{S}}^{\mathcal{F}}$ of graphs
`G : ∀ i, SimpleGraph (V i)` over `H : SimpleGraph ι` constrained by `S : ∀ i, Set (V i)`. -/
def hGenJoin (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i)) :
    SimpleGraph (Σ i : ι, V i) where
  Adj x y := (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
    (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ x.2 ∈ S x.1 ∧ y.2 ∈ S y.1)
  symm.symm
    | ⟨i, _⟩, ⟨_, _⟩, Or.inl ⟨h, huv⟩ => by cases h; exact Or.inl ⟨rfl, (G i).adj_symm huv⟩
    | ⟨_, _⟩, ⟨_, _⟩, Or.inr ⟨hne, hij, hu, hv⟩ => Or.inr ⟨hne.symm, H.adj_symm hij, hv, hu⟩
  loopless.irrefl
    | ⟨i, u⟩, Or.inl ⟨h, huu⟩ => by cases h; exact (G i).loopless.irrefl u huu
    | ⟨_, _⟩, Or.inr ⟨hne, _⟩ => hne rfl

theorem hGenJoin_def (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (S : ∀ i : ι, Set (V i)) :
    (hGenJoin H G S).Adj = fun x y ↦ (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
      (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ x.2 ∈ S x.1 ∧ y.2 ∈ S y.1) := by rfl

theorem hGenJoin_adj_iff {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {S : ∀ i : ι, Set (V i)} {x y : Σ i : ι, V i} :
    (hGenJoin H G S).Adj x y ↔ (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
      (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ x.2 ∈ S x.1 ∧ y.2 ∈ S y.1) := by rfl

@[simp] theorem hGenJoin_adj_mk_same {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {S : ∀ i : ι, Set (V i)} {i : ι} {u v : V i} :
    (hGenJoin H G S).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by simp [hGenJoin_adj_iff]

@[simp] theorem hGenJoin_adj_mk_of_ne {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {S : ∀ i : ι, Set (V i)} {i j : ι} (hij : i ≠ j) {u : V i} {v : V j} :
    (hGenJoin H G S).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ H.Adj i j ∧ u ∈ S i ∧ v ∈ S j := by
  simp [hGenJoin_adj_iff, hij]

/-- Decidability of adjacency in `hGenJoin H G S`. -/
instance instDecidableRelHGenJoinAdj [DecidableEq ι] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i)) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] [∀ i, DecidablePred (· ∈ S i)] :
    DecidableRel (hGenJoin H G S).Adj
  | ⟨i, u⟩, ⟨j, v⟩ => by
    by_cases hij : i = j
    · subst hij; exact decidable_of_iff' ((G i).Adj u v) hGenJoin_adj_mk_same
    · exact decidable_of_iff' (H.Adj i j ∧ u ∈ S i ∧ v ∈ S j) (hGenJoin_adj_mk_of_ne hij)

/-- `Option ι`-valued indexing map realizing `hGenJoin` as `hmJoin` without requiring `Fin k`. -/
def genJoinIndexingOption (S : ∀ i : ι, Set (V i)) [∀ i, DecidablePred (· ∈ S i)] (i : ι)
    (v : V i) : Option ι := if v ∈ S i then none else some i

theorem genJoinIndexingOption_def (S : ∀ i : ι, Set (V i)) [∀ i, DecidablePred (· ∈ S i)]
    (i : ι) (v : V i) :
    genJoinIndexingOption S i v = if v ∈ S i then none else some i := by rfl

@[simp] theorem genJoinIndexingOption_of_mem {S : ∀ i : ι, Set (V i)}
    [∀ i, DecidablePred (· ∈ S i)] {i : ι} {v : V i} (hv : v ∈ S i) :
    genJoinIndexingOption S i v = none := by simp [genJoinIndexingOption_def, hv]

@[simp] theorem genJoinIndexingOption_of_notMem {S : ∀ i : ι, Set (V i)}
    [∀ i, DecidablePred (· ∈ S i)] {i : ι} {v : V i} (hv : v ∉ S i) :
    genJoinIndexingOption S i v = some i := by simp [genJoinIndexingOption_def, hv]

/-- `Fin (k + 1)`-valued indexing map mapping `S i` to `0` and `(S i)ᶜ` to `(e i).succ`. -/
def genJoinIndexingMap {k : ℕ} (e : ι ≃ Fin k) (S : ∀ i : ι, Set (V i))
    [∀ i, DecidablePred (· ∈ S i)] (i : ι) (v : V i) : Fin (k + 1) :=
  if v ∈ S i then 0 else (e i).succ

theorem genJoinIndexingMap_def {k : ℕ} (e : ι ≃ Fin k) (S : ∀ i : ι, Set (V i))
    [∀ i, DecidablePred (· ∈ S i)] (i : ι) (v : V i) :
    genJoinIndexingMap e S i v = if v ∈ S i then 0 else (e i).succ := by rfl

@[simp] theorem genJoinIndexingMap_of_mem {k : ℕ} (e : ι ≃ Fin k) {S : ∀ i : ι, Set (V i)}
    [∀ i, DecidablePred (· ∈ S i)] {i : ι} {v : V i} (hv : v ∈ S i) :
    genJoinIndexingMap e S i v = 0 := by simp [genJoinIndexingMap_def, hv]

@[simp] theorem genJoinIndexingMap_of_notMem {k : ℕ} (e : ι ≃ Fin k) {S : ∀ i : ι, Set (V i)}
    [∀ i, DecidablePred (· ∈ S i)] {i : ι} {v : V i} (hv : v ∉ S i) :
    genJoinIndexingMap e S i v = (e i).succ := by simp [genJoinIndexingMap_def, hv]

/-- Realization of `hGenJoin H G S` as `hmJoin H G (genJoinIndexingOption S)`. -/
theorem hGenJoin_eq_hmJoin_option (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (S : ∀ i : ι, Set (V i)) [∀ i, DecidablePred (· ∈ S i)] :
    hGenJoin H G S = hmJoin H G (genJoinIndexingOption S) := by
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
  · subst hij; simp
  · rw [hGenJoin_adj_mk_of_ne hij, hmJoin_adj_mk_of_ne hij]
    by_cases hu : u ∈ S i <;> by_cases hv : v ∈ S j <;> simp [hu, hv, hij]

/-- Realization of `hGenJoin H G S` as an $H_{k+1}$-join via `genJoinIndexingMap e S`. -/
theorem hGenJoin_eq_hmJoin {k : ℕ} (e : ι ≃ Fin k) (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i)) [∀ i, DecidablePred (· ∈ S i)] :
    hGenJoin H G S = hmJoin H G (genJoinIndexingMap e S) := by
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
  · subst hij; simp
  · rw [hGenJoin_adj_mk_of_ne hij, hmJoin_adj_mk_of_ne hij]
    have hsucc : (e i).succ ≠ (e j).succ := fun h ↦ hij (e.injective (Fin.succ_inj.mp h))
    by_cases hu : u ∈ S i <;> by_cases hv : v ∈ S j <;>
      simp [hu, hv, hsucc, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Diagonal block `(i, i)` of `(hGenJoin H G S).adjMatrix R`. -/
theorem hGenJoin_adjMatrix_apply_same (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (S : ∀ i : ι, Set (V i)) (R : Type*) [Zero R] [One R] [DecidableRel (hGenJoin H G S).Adj]
    [∀ i, DecidableRel (G i).Adj] (i : ι) (u v : V i) :
    (hGenJoin H G S).adjMatrix R ⟨i, u⟩ ⟨i, v⟩ = (G i).adjMatrix R u v := by
  simp [SimpleGraph.adjMatrix_apply]

/-- Off-diagonal block `(i, j)` (`i ≠ j`) of `(hGenJoin H G S).adjMatrix R`. -/
theorem hGenJoin_adjMatrix_apply_of_ne (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (S : ∀ i : ι, Set (V i)) (R : Type*) [Semiring R] [DecidableRel H.Adj]
    [DecidableRel (hGenJoin H G S).Adj] {i j : ι} (hij : i ≠ j) (u : V i) (v : V j) :
    (hGenJoin H G S).adjMatrix R ⟨i, u⟩ ⟨j, v⟩ =
      H.adjMatrix R i j * (Matrix.replicateCol Unit (charVec (S i) R) *
        (Matrix.replicateCol Unit (charVec (S j) R))ᵀ) u v := by
  classical
  by_cases hH : H.Adj i j <;> by_cases hu : u ∈ S i <;> by_cases hv : v ∈ S j <;>
    simp [SimpleGraph.adjMatrix_apply, Matrix.mul_apply, hij, hH, hu, hv]

/-- Global block-join decomposition of `(hGenJoin H G S).adjMatrix R`. -/
theorem hGenJoin_adjMatrix [Fintype ι] [DecidableEq ι] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i)) (R : Type*) [CommSemiring R]
    [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] [DecidableRel (hGenJoin H G S).Adj] :
    (hGenJoin H G S).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R)
        (fun i ↦ Matrix.replicateCol Unit (charVec (S i) R)) := by
  rw [blockJoinMatrix_def]; ext ⟨i, u⟩ ⟨j, v⟩
  rw [Matrix.add_apply, blockDiag_mul_mul_transpose_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.replicateCol_apply, joinAdjLift_apply]
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_add,
      hGenJoin_adjMatrix_apply_of_ne H G S R hij u v]
    simp [Matrix.mul_apply]

end HGenJoin

/-! ### 2. $(k, \tau)$-Regular sets and carried eigenvalues -/

section KTauRegular

/-- A subset `S ⊆ V` is **$(k, \tau)$-regular** in `G` if every vertex in `S` has `k` neighbors
in `S` and every vertex outside `S` has `τ` neighbors in `S`. -/
def IsKTauRegularSet {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (k τ : ℕ) : Prop :=
  (∀ v ∈ S, (@Finset.filter V (fun u ↦ u ∈ S ∧ G.Adj v u) (Classical.decPred _)
      Finset.univ).card = k) ∧
    (∀ v ∉ S, (@Finset.filter V (fun u ↦ u ∈ S ∧ G.Adj v u) (Classical.decPred _)
      Finset.univ).card = τ)

theorem isKTauRegularSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (k τ : ℕ) :
    IsKTauRegularSet G S k τ =
      ((∀ v ∈ S, (@Finset.filter V (fun u ↦ u ∈ S ∧ G.Adj v u) (Classical.decPred _)
          Finset.univ).card = k) ∧
        (∀ v ∉ S, (@Finset.filter V (fun u ↦ u ∈ S ∧ G.Adj v u) (Classical.decPred _)
          Finset.univ).card = τ)) := by rfl

theorem isKTauRegularSet_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)] [DecidableRel G.Adj] (k τ : ℕ) :
    IsKTauRegularSet G S k τ ↔
      (∀ v ∈ S, (Finset.univ.filter fun u : V ↦ u ∈ S ∧ G.Adj v u).card = k) ∧
        (∀ v ∉ S, (Finset.univ.filter fun u : V ↦ u ∈ S ∧ G.Adj v u).card = τ) := by
  simp only [isKTauRegularSet_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ by convert h1 v hv, fun v hv ↦ by convert h2 v hv⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ by convert h1 v hv, fun v hv ↦ by convert h2 v hv⟩⟩

/-- Characteristic vector action of `G.adjMatrix ℝ` on a `(k, τ)`-regular set `S`. -/
theorem adjMatrix_mulVec_charVec_of_isKTauRegularSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {k τ : ℕ}
    (hS : IsKTauRegularSet G S k τ) :
    G.adjMatrix ℝ *ᵥ charVec S ℝ = ((k : ℝ) - τ) • charVec S ℝ + (τ : ℝ) • 1 := by
  classical
  rw [isKTauRegularSet_iff] at hS; ext v
  have hsum : (∑ u : V, (if G.Adj v u then (1 : ℝ) else 0) * charVec S ℝ u) =
      ((Finset.univ.filter fun u : V ↦ u ∈ S ∧ G.Adj v u).card : ℝ) := by
    have hite : ∀ u : V, (if G.Adj v u then (1 : ℝ) else 0) * charVec S ℝ u =
        if u ∈ S ∧ G.Adj v u then 1 else 0 := fun u ↦ by
      by_cases hadj : G.Adj v u <;> by_cases hu : u ∈ S <;> simp [hadj, hu]
    simp_rw [hite, Finset.sum_boole]
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.add_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, hsum]
  by_cases hv : v ∈ S
  · rw [hS.1 v hv, charVec_apply_of_mem _ hv]; ring
  · rw [hS.2 v hv, charVec_apply_of_notMem _ hv]; ring

private lemma dotProduct_charVec_eigenvector_of_isKTauRegularSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {k τ : ℕ}
    (hS : IsKTauRegularSet G S k τ) {lam : ℝ} {x : V → ℝ} (hx : x ∈ G.eigenspace lam) :
    (lam - ((k : ℝ) - τ)) * (charVec S ℝ ⬝ᵥ x) = (τ : ℝ) * (1 ⬝ᵥ x) := by
  rw [SimpleGraph.mem_eigenspace_iff] at hx
  have h1 : charVec S ℝ ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (G.adjMatrix ℝ *ᵥ charVec S ℝ) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (G.isSymm_adjMatrix : (G.adjMatrix ℝ).IsSymm).eq]
  rw [hx, dotProduct_smul, smul_eq_mul] at h1
  rw [adjMatrix_mulVec_charVec_of_isKTauRegularSet hS, add_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  linarith

/-- If `S` is `(k, τ)`-regular with `0 < τ`, then `lam : ℝ` is non-main iff `lam = k - τ` or
`charVec S ℝ` is orthogonal to `G.eigenspace lam`. -/
theorem isNonMain_iff_of_isKTauRegularSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {k τ : ℕ}
    (hS : IsKTauRegularSet G S k τ) (htau : 0 < τ) (lam : ℝ) :
    ¬ G.IsMainEigenvalue lam ↔
      lam = (k : ℝ) - τ ∨ ∀ x ∈ G.eigenspace lam, charVec S ℝ ⬝ᵥ x = 0 := by
  constructor
  · intro hnon; by_cases hlam : lam = (k : ℝ) - τ
    · exact Or.inl hlam
    · refine Or.inr fun x hx ↦ ?_
      have hdot := dotProduct_charVec_eigenvector_of_isKTauRegularSet hS hx
      have hsum : (1 : V → ℝ) ⬝ᵥ x = 0 := by
        by_contra hne; apply hnon; rw [SimpleGraph.isMainEigenvalue_iff]
        exact ⟨x, (G.mem_eigenspace_iff lam x).mp hx, by simpa [dotProduct] using hne⟩
      rw [hsum, mul_zero] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left (sub_ne_zero.mpr hlam)
  · rintro (rfl | horth) hmain
    · obtain ⟨x, hxmul, hxsum⟩ := (SimpleGraph.isMainEigenvalue_iff _ _).mp hmain
      have hdot := dotProduct_charVec_eigenvector_of_isKTauRegularSet hS
        ((G.mem_eigenspace_iff _ x).mpr hxmul)
      rw [sub_self, zero_mul] at hdot
      exact hxsum (by simpa [dotProduct] using
        (mul_eq_zero.mp hdot.symm).resolve_left (Nat.cast_ne_zero.mpr htau.ne'))
    · obtain ⟨x, hxmul, hxsum⟩ := (SimpleGraph.isMainEigenvalue_iff _ _).mp hmain
      have hx := (G.mem_eigenspace_iff lam x).mpr hxmul
      have hdot := dotProduct_charVec_eigenvector_of_isKTauRegularSet hS hx
      rw [horth x hx, mul_zero] at hdot
      exact hxsum (by simpa [dotProduct] using
        (mul_eq_zero.mp hdot.symm).resolve_left (Nat.cast_ne_zero.mpr htau.ne'))

/-- Eigenvalue multiplicity lower bound for `hGenJoin H G S` when `charVec (S i) ℝ` is orthogonal
to `(G i).eigenspace lam`. -/
theorem eigenvalueMultiplicity_hGenJoin_ge_of_ortho {ι : Type*} {V : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (hGenJoin H G S).Adj] {i : ι} {lam : ℝ}
    (hspec : lam ∈ (G i).spectrumMultiset)
    (horth : ∀ x ∈ (G i).eigenspace lam, charVec (S i) ℝ ⬝ᵥ x = 0) :
    (G i).eigenvalueMultiplicity lam ≤ (hGenJoin H G S).eigenvalueMultiplicity lam := by
  classical
  have hnon : IsENonMainEigenvalue ((G i).adjMatrix ℝ)
      (Matrix.replicateCol Unit (charVec (S i) ℝ)) lam := by
    rw [isENonMainEigenvalue_iff]; refine ⟨?_, fun x hx ↦ ?_⟩
    · obtain ⟨x, hxne, hxmem⟩ :=
        (SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector _ _).mp hspec
      exact ⟨x, hxne, ((G i).mem_eigenspace_iff lam x).mp hxmem⟩
    · ext ⟨⟩; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
        horth x (((G i).mem_eigenspace_iff lam x).mpr hx)
  have hge := blockHmJoin_eigenvalueMultiplicity_nonmain_ge H
    (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ Matrix.replicateCol Unit (charVec (S j) ℝ)) hnon
  rw [← hGenJoin_adjMatrix H G S ℝ] at hge
  simpa only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def] using hge

/-- If `lam ∈ (G i).spectrumMultiset` and `charVec (S i) ℝ ⊥ eigenspace lam`, then
`lam ∈ (hGenJoin H G S).spectrumMultiset`. -/
theorem mem_spectrumMultiset_hGenJoin_of_ortho {ι : Type*} {V : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (hGenJoin H G S).Adj] {i : ι} {lam : ℝ}
    (hspec : lam ∈ (G i).spectrumMultiset)
    (horth : ∀ x ∈ (G i).eigenspace lam, charVec (S i) ℝ ⬝ᵥ x = 0) :
    lam ∈ (hGenJoin H G S).spectrumMultiset :=
  (SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _ _).mpr
    (lt_of_lt_of_le ((SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _ _).mp hspec)
      (eigenvalueMultiplicity_hGenJoin_ge_of_ortho H G S hspec horth))

/-- If each `S j` or `(S j)ᶜ` is `(k j, tau j)`-regular and `lam ∈ (G i).spectrumMultiset` is
non-main with `lam ≠ k i - tau i`, then `lam ∈ (hGenJoin H G S).spectrumMultiset`. -/
theorem mem_spectrumMultiset_hGenJoin_of_isKTauRegularSet {ι : Type*} {V : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (S : ∀ i : ι, Set (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (hGenJoin H G S).Adj] (k tau : ι → ℕ)
    (hreg : ∀ j, IsKTauRegularSet (G j) (S j) (k j) (tau j) ∨
      IsKTauRegularSet (G j) (S j)ᶜ (k j) (tau j))
    {i : ι} {lam : ℝ} (hspec : lam ∈ (G i).spectrumMultiset)
    (hnon : ¬ (G i).IsMainEigenvalue lam) (hne : lam ≠ (k i : ℝ) - tau i) :
    lam ∈ (hGenJoin H G S).spectrumMultiset := by
  refine mem_spectrumMultiset_hGenJoin_of_ortho H G S hspec fun x hx ↦ ?_
  have hsum : (1 : V i → ℝ) ⬝ᵥ x = 0 := by
    by_contra h1x; apply hnon; rw [SimpleGraph.isMainEigenvalue_iff]
    exact ⟨x, ((G i).mem_eigenspace_iff lam x).mp hx, by simpa [dotProduct] using h1x⟩
  rcases hreg i with hS | hSc
  · have hdot := dotProduct_charVec_eigenvector_of_isKTauRegularSet hS hx
    rw [hsum, mul_zero] at hdot; exact (mul_eq_zero.mp hdot).resolve_left (sub_ne_zero.mpr hne)
  · have hdot := dotProduct_charVec_eigenvector_of_isKTauRegularSet hSc hx
    rw [hsum, mul_zero] at hdot
    have hcomp := (mul_eq_zero.mp hdot).resolve_left (sub_ne_zero.mpr hne)
    have hadd : charVec (S i) ℝ + charVec (S i)ᶜ ℝ = 1 := by
      ext v; by_cases hv : v ∈ S i <;> simp [hv]
    have hds : (charVec (S i) ℝ + charVec (S i)ᶜ ℝ) ⬝ᵥ x = 0 := by rw [hadd, hsum]
    rwa [add_dotProduct, hcomp, add_zero] at hds

end KTauRegular

/-! ### 3. Universal spectrum of $H$-generalized join -/

section UniversalGenJoin
variable {ι : Type*} {V : ι → Type*}

/-- Diagonal degree shift `w_i • diag(1_{S_i})` on `V i` induced by inter-component edges. -/
noncomputable def genJoinDegShift [Fintype ι] [∀ l, Fintype (V l)] (H : SimpleGraph ι)
    (S : ∀ l : ι, Set (V l)) (i : ι) [DecidableEq (V i)] (R : Type*) [Semiring R]
    [DecidableRel H.Adj] [∀ l, DecidablePred (· ∈ S l)] : Matrix (V i) (V i) R :=
  (∑ l : ι, if H.Adj i l then ((Finset.univ.filter fun u : V l ↦ u ∈ S l).card : R) else 0) •
    Matrix.diagonal (charVec (S i) R)

theorem genJoinDegShift_def [Fintype ι] [∀ l, Fintype (V l)] (H : SimpleGraph ι)
    (S : ∀ l : ι, Set (V l)) (i : ι) [DecidableEq (V i)] (R : Type*) [Semiring R]
    [DecidableRel H.Adj] [∀ l, DecidablePred (· ∈ S l)] :
    genJoinDegShift H S i R = (∑ l : ι, if H.Adj i l then
      ((Finset.univ.filter fun u : V l ↦ u ∈ S l).card : R) else 0) •
        Matrix.diagonal (charVec (S i) R) := by rfl

@[simp] theorem genJoinDegShift_map [Fintype ι] [∀ l, Fintype (V l)] {i : ι}
    [DecidableEq (V i)] {R R' : Type*} [Semiring R] [Semiring R'] (H : SimpleGraph ι)
    (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj] [∀ l, DecidablePred (· ∈ S l)] (f : R →+* R') :
    (genJoinDegShift H S i R).map f = genJoinDegShift H S i R' := by
  ext u v; by_cases huv : u = v
  · subst huv; by_cases hu : u ∈ S i <;> simp [genJoinDegShift_def, hu, map_sum, apply_ite f]
  · simp [genJoinDegShift_def, huv]

/-- Vertex degree formula in `hGenJoin H G S`: vertices outside `S i` receive zero shift. -/
theorem hGenJoin_degree_eq [Fintype ι] [∀ l, Fintype (V l)] (H : SimpleGraph ι)
    (G : ∀ l : ι, SimpleGraph (V l)) (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj]
    [∀ l, DecidableRel (G l).Adj] [∀ l, DecidablePred (· ∈ S l)]
    [DecidableRel (hGenJoin H G S).Adj] (i : ι) (u : V i) :
    (hGenJoin H G S).degree ⟨i, u⟩ =
      (G i).degree u + if u ∈ S i then
          ∑ l : ι, if H.Adj i l then (Finset.univ.filter fun w : V l ↦ w ∈ S l).card else 0
        else 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hdeg : (hGenJoin H G S).degree ⟨i, u⟩ =
      ∑ x : Σ l, V l, if (hGenJoin H G S).Adj ⟨i, u⟩ x then 1 else 0 := by
    simpa using (hGenJoin H G S).degree_eq_sum_if_adj (R := ℕ) ⟨i, u⟩
  have hdeg_i : (G i).degree u = ∑ w : V i, if (G i).Adj u w then 1 else 0 := by
    simpa using (G i).degree_eq_sum_if_adj (R := ℕ) u
  rw [hdeg, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hself : (∑ w : V i, if (hGenJoin H G S).Adj ⟨i, u⟩ ⟨i, w⟩ then 1 else 0) =
      (G i).degree u := by rw [hdeg_i]; exact Finset.sum_congr rfl fun w _ ↦ by simp
  rw [hself]; congr 1
  have hterm : ∀ l ∈ Finset.univ.erase i,
      (∑ w : V l, if (hGenJoin H G S).Adj ⟨i, u⟩ ⟨l, w⟩ then 1 else 0) = if u ∈ S i then
        if H.Adj i l then (Finset.univ.filter fun w : V l ↦ w ∈ S l).card else 0 else 0 := by
    intro l hl; have hil : i ≠ l := (Finset.mem_erase.mp hl).1.symm
    simp_rw [hGenJoin_adj_mk_of_ne hil]
    by_cases hu : u ∈ S i <;> by_cases hH : H.Adj i l
    · simp only [hu, hH, true_and, ↓reduceIte]; rw [Finset.card_filter]
    all_goals simp [hu, hH]
  rw [Finset.sum_congr rfl hterm]
  by_cases hu : u ∈ S i
  · simp only [hu, ↓reduceIte]
    have hirr : (if H.Adj i i then (Finset.univ.filter fun w : V i ↦ w ∈ S i).card else 0) = 0 := by
      simp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hirr, zero_add]
  · simp [hu]

/-- Block-diagonal degree matrix of `hGenJoin H G S`. -/
theorem hGenJoin_degMatrix [Fintype ι] [DecidableEq ι] [∀ l, Fintype (V l)]
    [∀ l, DecidableEq (V l)] (H : SimpleGraph ι) (G : ∀ l : ι, SimpleGraph (V l))
    (S : ∀ l : ι, Set (V l)) (R : Type*) [CommSemiring R] [DecidableRel H.Adj]
    [∀ l, DecidableRel (G l).Adj] [∀ l, DecidablePred (· ∈ S l)]
    [DecidableRel (hGenJoin H G S).Adj] :
    (hGenJoin H G S).degMatrix R =
      Matrix.blockDiagonal' (fun i ↦ (G i).degMatrix R + genJoinDegShift H S i R) := by
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
  · subst hij; by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, Matrix.blockDiagonal'_apply_eq,
        Matrix.add_apply, genJoinDegShift_def, hGenJoin_degree_eq H G S i u]
      by_cases hu : u ∈ S i <;> simp [hu, Nat.cast_sum, apply_ite Nat.cast]
    · simp [SimpleGraph.degMatrix, huv, genJoinDegShift_def]
  · have hne : (⟨i, u⟩ : Σ l, V l) ≠ ⟨j, v⟩ := by simp [hij]
    simp [SimpleGraph.degMatrix, hne, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

/-- The `W × Fin 2` rank-2 lift matrix with column `0` = `1` and column `1` = `charVec S R`. -/
noncomputable def genJoinLMatrix {W : Type*} (S : Set W) (R : Type*) [Zero R] [One R] :
    Matrix W (Fin 2) R := Matrix.of fun v t ↦ if t = 0 then 1 else charVec S R v

theorem genJoinLMatrix_def {W : Type*} (S : Set W) (R : Type*) [Zero R] [One R] :
    genJoinLMatrix S R = Matrix.of fun v t ↦ if t = 0 then 1 else charVec S R v := by rfl

@[simp] theorem genJoinLMatrix_apply_zero {W : Type*} (S : Set W) (R : Type*) [Zero R] [One R]
    (v : W) : genJoinLMatrix S R v 0 = 1 := by simp [genJoinLMatrix_def]

@[simp] theorem genJoinLMatrix_apply_one {W : Type*} (S : Set W) (R : Type*) [Zero R] [One R]
    (v : W) : genJoinLMatrix S R v 1 = charVec S R v := by simp [genJoinLMatrix_def]

@[simp] theorem genJoinLMatrix_map {W R R' : Type*} (S : Set W) [NonAssocSemiring R]
    [NonAssocSemiring R'] (f : R →+* R') :
    (genJoinLMatrix S R).map f = genJoinLMatrix S R' := by
  ext v t; fin_cases t
  · simp
  · by_cases hv : v ∈ S <;> simp [hv]

/-- Rank-2 off-diagonal coupling matrix on `Σ _ : ι, Fin 2`, carrying `γ` on `(0, 0)` and
`α * H.adjMatrix R i j` on `(1, 1)` for `i ≠ j`. -/
def genJoinCoupling [DecidableEq ι] {R : Type*} [Zero R] [One R] [Mul R] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (α γ : R) : Matrix (Σ _ : ι, Fin 2) (Σ _ : ι, Fin 2) R :=
  Matrix.of fun x y ↦ if x.1 = y.1 then 0 else if x.2 = 0 ∧ y.2 = 0 then γ else
    if x.2 = 1 ∧ y.2 = 1 then α * H.adjMatrix R x.1 y.1 else 0

theorem genJoinCoupling_def [DecidableEq ι] {R : Type*} [Zero R] [One R] [Mul R]
    (H : SimpleGraph ι) [DecidableRel H.Adj] (α γ : R) :
    genJoinCoupling H α γ = Matrix.of fun x y : Σ _ : ι, Fin 2 ↦
      if x.1 = y.1 then 0 else if x.2 = 0 ∧ y.2 = 0 then γ else
        if x.2 = 1 ∧ y.2 = 1 then α * H.adjMatrix R x.1 y.1 else 0 := by rfl

@[simp] theorem genJoinCoupling_apply_same [DecidableEq ι] {R : Type*} [Zero R] [One R] [Mul R]
    (H : SimpleGraph ι) [DecidableRel H.Adj] (α γ : R) (i : ι) (a b : Fin 2) :
    genJoinCoupling H α γ ⟨i, a⟩ ⟨i, b⟩ = 0 := by simp [genJoinCoupling_def]

@[simp] theorem genJoinCoupling_apply_ne [DecidableEq ι] {R : Type*} [Zero R] [One R] [Mul R]
    (H : SimpleGraph ι) [DecidableRel H.Adj] (α γ : R) {i j : ι} (hij : i ≠ j) (a b : Fin 2) :
    genJoinCoupling H α γ ⟨i, a⟩ ⟨j, b⟩ =
      if a = 0 ∧ b = 0 then γ else if a = 1 ∧ b = 1 then α * H.adjMatrix R i j else 0 := by
  simp [genJoinCoupling_def, hij]

@[simp] theorem genJoinCoupling_map [DecidableEq ι] {R R' : Type*} [NonAssocSemiring R]
    [NonAssocSemiring R'] (H : SimpleGraph ι) [DecidableRel H.Adj] (α γ : R) (f : R →+* R') :
    (genJoinCoupling H α γ).map f = genJoinCoupling H (f α) (f γ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij; simp [genJoinCoupling_def]
  · fin_cases a <;> fin_cases b <;>
      simp [genJoinCoupling_def, hij, SimpleGraph.adjMatrix_apply, apply_ite f]

/-- Off-diagonal block `(i, j)` (`i ≠ j`) of `universalAdjMatrix (hGenJoin H G S) α β γ δ R`. -/
theorem hGenJoin_universalAdjMatrix_apply_of_ne [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)] (H : SimpleGraph ι)
    (G : ∀ l : ι, SimpleGraph (V l)) (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj]
    [DecidableRel (hGenJoin H G S).Adj] {R : Type*} [CommRing R] (α β γ δ : R) {i j : ι}
    (hij : i ≠ j) (u : V i) (v : V j) :
    universalAdjMatrix (hGenJoin H G S) α β γ δ ⟨i, u⟩ ⟨j, v⟩ =
      α * H.adjMatrix R i j * charVec (S i) R u * charVec (S j) R v + γ := by
  have hne : (⟨i, u⟩ : Σ l, V l) ≠ ⟨j, v⟩ := by simp [hij]
  by_cases hH : H.Adj i j <;> by_cases hu : u ∈ S i <;> by_cases hv : v ∈ S j <;>
    simp [universalAdjMatrix_apply, hne, hij, SimpleGraph.adjMatrix_apply, hH, hu, hv]

/-- Universal adjacency matrix of `hGenJoin H G S` as a rank-2 block-diagonal perturbation. -/
theorem hGenJoin_universalAdjMatrix [Fintype ι] [DecidableEq ι] [∀ l, Fintype (V l)]
    [∀ l, DecidableEq (V l)] (H : SimpleGraph ι) (G : ∀ l : ι, SimpleGraph (V l))
    (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj] [∀ l, DecidableRel (G l).Adj]
    [∀ l, DecidablePred (· ∈ S l)] [DecidableRel (hGenJoin H G S).Adj] {R : Type*}
    [CommRing R] (α β γ δ : R) :
    universalAdjMatrix (hGenJoin H G S) α β γ δ =
      Matrix.blockDiagonal' (fun i ↦ universalAdjMatrix (G i) α β γ δ +
          δ • genJoinDegShift H S i R) +
        Matrix.blockDiagonal' (fun i ↦ genJoinLMatrix (S i) R) * genJoinCoupling H α γ *
          (Matrix.blockDiagonal' (fun i ↦ genJoinLMatrix (S i) R))ᵀ := by
  ext ⟨i, u⟩ ⟨j, v⟩; rw [Matrix.add_apply, blockDiag_mul_mul_transpose_apply]
  simp only [Fin.sum_univ_two, genJoinLMatrix_apply_zero, genJoinLMatrix_apply_one]
  by_cases hij : i = j
  · subst hij; simp only [genJoinCoupling_apply_same, mul_zero, zero_mul, add_zero,
      Matrix.blockDiagonal'_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      universalAdjMatrix_apply, hGenJoin_adj_mk_same, hGenJoin_degree_eq H G S i u,
      genJoinDegShift_def]
    by_cases huv : u = v
    · subst huv; by_cases hu : u ∈ S i
      · simp [hu, Nat.cast_sum, apply_ite Nat.cast]; ring
      · simp [hu]
    · simp [huv]
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_add,
      hGenJoin_universalAdjMatrix_apply_of_ne H G S α β γ δ hij u v]
    simp only [Fin.isValue, genJoinCoupling_apply_ne H α γ hij, h01, h01.symm, and_self, and_false,
      false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]; ring

/-- Specialization `γ = 0` of `hGenJoin_universalAdjMatrix` to `blockWeightJoinMatrix`. -/
theorem hGenJoin_universalAdjMatrix_gamma_zero [Fintype ι] [DecidableEq ι] [∀ l, Fintype (V l)]
    [∀ l, DecidableEq (V l)] (H : SimpleGraph ι) (G : ∀ l : ι, SimpleGraph (V l))
    (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj] [∀ l, DecidableRel (G l).Adj]
    [∀ l, DecidablePred (· ∈ S l)] [DecidableRel (hGenJoin H G S).Adj] {R : Type*}
    [CommRing R] (α β δ : R) :
    universalAdjMatrix (hGenJoin H G S) α β 0 δ =
      blockWeightJoinMatrix (α • H.adjMatrix R)
        (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • genJoinDegShift H S i R)
        (fun i ↦ Matrix.replicateCol Unit (charVec (S i) R)) := by
  rw [hGenJoin_universalAdjMatrix, blockWeightJoinMatrix_def]; congr 1; ext ⟨i, u⟩ ⟨j, v⟩
  rw [blockDiag_mul_mul_transpose_apply, blockDiag_mul_mul_transpose_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
    genJoinLMatrix_apply_zero, genJoinLMatrix_apply_one, Matrix.replicateCol_apply]
  by_cases hij : i = j
  · subst hij; simp [joinWeightLift_apply]
  · simp [joinWeightLift_apply, hij, h01, h01.symm]

/-- Compressed rational main-function matrix for `universalAdjMatrix (hGenJoin H G S) α β γ δ`. -/
noncomputable def genJoinTildeRat [Fintype ι] [DecidableEq ι] [∀ l, Fintype (V l)]
    [∀ l, DecidableEq (V l)] {K : Type*} [Field K] (H : SimpleGraph ι)
    (G : ∀ l : ι, SimpleGraph (V l)) (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj]
    [∀ l, DecidableRel (G l).Adj] [∀ l, DecidablePred (· ∈ S l)] (α β γ δ : K) :
    Matrix (Σ _ : ι, Fin 2) (Σ _ : ι, Fin 2) (RatFunc K) :=
  1 - Matrix.blockDiagonal' (fun i ↦
      ratMainFuncDiag (universalAdjMatrix (G i) α β γ δ + δ • genJoinDegShift H S i K)
        (genJoinLMatrix (S i) K)) *
    (genJoinCoupling H α γ).map (RatFunc.C : K →+* RatFunc K)

theorem genJoinTildeRat_def [Fintype ι] [DecidableEq ι] [∀ l, Fintype (V l)]
    [∀ l, DecidableEq (V l)] {K : Type*} [Field K] (H : SimpleGraph ι)
    (G : ∀ l : ι, SimpleGraph (V l)) (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj]
    [∀ l, DecidableRel (G l).Adj] [∀ l, DecidablePred (· ∈ S l)] (α β γ δ : K) :
    genJoinTildeRat H G S α β γ δ =
      1 - Matrix.blockDiagonal' (fun i ↦
          ratMainFuncDiag (universalAdjMatrix (G i) α β γ δ + δ • genJoinDegShift H S i K)
            (genJoinLMatrix (S i) K)) *
        (genJoinCoupling H α γ).map (RatFunc.C : K →+* RatFunc K) := by rfl

/-- Characteristic determinant formula over `RatFunc K` for `universalAdjMatrix (hGenJoin H G S)`.
-/
theorem hGenJoin_universal_ratFunc_det [Fintype ι] [DecidableEq ι] [∀ l, Fintype (V l)]
    [∀ l, DecidableEq (V l)] {K : Type*} [Field K] (H : SimpleGraph ι)
    (G : ∀ l : ι, SimpleGraph (V l)) (S : ∀ l : ι, Set (V l)) [DecidableRel H.Adj]
    [∀ l, DecidableRel (G l).Adj] [∀ l, DecidablePred (· ∈ S l)]
    [DecidableRel (hGenJoin H G S).Adj] (α β γ δ : K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
        (universalAdjMatrix (hGenJoin H G S) α β γ δ).map
          (RatFunc.C : K →+* RatFunc K)).det =
      (∏ i : ι, algebraMap K[X] (RatFunc K)
          (universalAdjMatrix (G i) α β γ δ + δ • genJoinDegShift H S i K).charpoly) *
        (genJoinTildeRat H G S α β γ δ).det := by
  let M : ∀ i, Matrix (V i) (V i) K :=
    fun i ↦ universalAdjMatrix (G i) α β γ δ + δ • genJoinDegShift H S i K
  let A : ∀ i, Matrix (V i) (V i) (RatFunc K) :=
    fun i ↦ (RatFunc.X : RatFunc K) • 1 - (M i).map (RatFunc.C : K →+* RatFunc K)
  let L : ∀ i, Matrix (V i) (Fin 2) (RatFunc K) := fun i ↦ genJoinLMatrix (S i) (RatFunc K)
  let C : Matrix (Σ _ : ι, Fin 2) (Σ _ : ι, Fin 2) (RatFunc K) :=
    (genJoinCoupling H α γ).map (RatFunc.C : K →+* RatFunc K)
  have hmat :
      (RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
          (universalAdjMatrix (hGenJoin H G S) α β γ δ).map (RatFunc.C : K →+* RatFunc K) =
        Matrix.blockDiagonal' A + Matrix.blockDiagonal' L * (-C) * (Matrix.blockDiagonal' L)ᵀ := by
    rw [hGenJoin_universalAdjMatrix H G S α β γ δ,
      Matrix.map_add _ (map_add (RatFunc.C : K →+* RatFunc K)),
      Matrix.blockDiagonal'_map _ _ (map_zero _), Matrix.map_mul, Matrix.map_mul,
      Matrix.blockDiagonal'_map _ _ (map_zero _), Matrix.transpose_map,
      Matrix.blockDiagonal'_map _ _ (map_zero _)]
    have hL : (fun i ↦ (genJoinLMatrix (S i) K).map (RatFunc.C : K →+* RatFunc K)) = L :=
      funext fun i ↦ genJoinLMatrix_map (S i) (RatFunc.C : K →+* RatFunc K)
    have hdiag : (RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
          Matrix.blockDiagonal' (fun i ↦ (M i).map (RatFunc.C : K →+* RatFunc K)) =
        Matrix.blockDiagonal' A := by
      ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
      · subst hij; by_cases huv : u = v <;> simp [A, huv]
      · simp [A, hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rw [hL, sub_add_eq_sub_sub, hdiag, sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.neg_mul]
  rw [hmat, det_blockDiagonal_add_mul_blockDiagonal A
    (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ratFuncCharmatrix (M i))) L L (-C)]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ det_ratFuncCharmatrix (M i)
  · congr 1; rw [genJoinTildeRat_def]; simp only [Matrix.mul_neg, ← sub_eq_add_neg]
    congr 2; ext i; congr 1; funext a b; simp [ratMainFunc_def, A, L, M, genJoinLMatrix_map]

/-- Square-root version of `genJoinLMatrix` over `ℝ` with column `0` = `√γ • 1` and column `1` =
`charVec S ℝ`. -/
noncomputable def genJoinLMatrixSqrt {W : Type*} (S : Set W) (γ : ℝ) : Matrix W (Fin 2) ℝ :=
  Matrix.of fun v t ↦ if t = 0 then Real.sqrt γ else charVec S ℝ v

theorem genJoinLMatrixSqrt_def {W : Type*} (S : Set W) (γ : ℝ) :
    genJoinLMatrixSqrt S γ = Matrix.of fun v t ↦ if t = 0 then Real.sqrt γ else charVec S ℝ v :=
  by rfl

theorem genJoinLMatrixSqrt_eq_mul {W : Type*} (S : Set W) (γ : ℝ) :
    genJoinLMatrixSqrt S γ = genJoinLMatrix S ℝ * Matrix.diagonal ![Real.sqrt γ, 1] := by
  ext v t; rw [genJoinLMatrixSqrt_def, Matrix.mul_diagonal]; fin_cases t <;> simp

/-- Entrywise expansion of `(genJoinLMatrixSqrt S γ)ᵀ * A * genJoinLMatrixSqrt S γ` for `0 ≤ γ`.
-/
theorem genJoinLMatrixSqrt_transpose_mul_self {W : Type*} [Fintype W] (S : Set W) {γ : ℝ}
    (hγ : 0 ≤ γ) (A : Matrix W W ℝ) :
    (genJoinLMatrixSqrt S γ)ᵀ * A * genJoinLMatrixSqrt S γ =
      ![![γ * ((Matrix.replicateCol Unit (1 : W → ℝ))ᵀ * A *
              Matrix.replicateCol Unit (1 : W → ℝ)) () (),
          Real.sqrt γ * ((Matrix.replicateCol Unit (1 : W → ℝ))ᵀ * A *
              Matrix.replicateCol Unit (charVec S ℝ)) () ()],
        ![Real.sqrt γ * ((Matrix.replicateCol Unit (charVec S ℝ))ᵀ * A *
              Matrix.replicateCol Unit (1 : W → ℝ)) () (),
          ((Matrix.replicateCol Unit (charVec S ℝ))ᵀ * A *
              Matrix.replicateCol Unit (charVec S ℝ)) () ()]] := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, genJoinLMatrixSqrt_def,
      Matrix.of_apply, ↓reduceIte, Pi.one_apply, one_mul, mul_one]
    calc ∑ x : W, (∑ y : W, Real.sqrt γ * A y x) * Real.sqrt γ
          = ∑ x : W, Real.sqrt γ * (Real.sqrt γ * ∑ y : W, A y x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← Finset.mul_sum, mul_comm]
        _ = (Real.sqrt γ * Real.sqrt γ) * ∑ x : W, ∑ y : W, A y x := by
            simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
        _ = γ * ∑ x : W, ∑ y : W, A y x := by rw [Real.mul_self_sqrt hγ]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, genJoinLMatrixSqrt_def, Matrix.of_apply, ↓reduceIte, h10,
      Pi.one_apply, one_mul]
    simp_rw [← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, genJoinLMatrixSqrt_def, Matrix.of_apply, h10, ↓reduceIte,
      Pi.one_apply, mul_one]
    rw [← Finset.sum_mul, mul_comm]
  · simp [genJoinLMatrixSqrt_def]

end UniversalGenJoin

/-! ### 4. Evaluation of main functions -/

section MainCorollary
variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

private lemma universalAdjMatrix_mulVec_one_apply {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β γ δ : R) (v : V) :
    (universalAdjMatrix G α β γ δ *ᵥ (1 : V → R)) v =
      β + γ * Fintype.card V + (α + δ) * (G.degree v : R) := by
  simp only [universalAdjMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  have hA : (G.adjMatrix R *ᵥ (1 : V → R)) v = (G.degree v : R) := by
    have hf : Finset.univ.filter (fun u : V ↦ G.Adj v u) = G.neighborFinset v := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    calc (G.adjMatrix R *ᵥ (1 : V → R)) v
        = ∑ u : V, if G.Adj v u then (1 : R) else 0 := by
          simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      _ = (G.degree v : R) := by rw [Finset.sum_boole, hf, G.card_neighborFinset_eq_degree]
  have hJ : (AssociationScheme.allOnes V R *ᵥ (1 : V → R)) v = (Fintype.card V : R) := by
    simp [Matrix.mulVec, dotProduct, AssociationScheme.allOnes_apply]
  have hD : (G.degMatrix R *ᵥ (1 : V → R)) v = (G.degree v : R) := by
    simp [Matrix.mulVec, SimpleGraph.degMatrix]
  rw [hA, hJ, hD]; ring

private lemma universalAdjMatrix_map_C (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β γ δ : K) :
    (universalAdjMatrix G α β γ δ).map (RatFunc.C : K →+* RatFunc K) =
      universalAdjMatrix G (RatFunc.C α) (RatFunc.C β) (RatFunc.C γ) (RatFunc.C δ) := by
  ext u v; by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
    simp [universalAdjMatrix_apply, huv, hadj]

private lemma scalarMainFunc_col_one_of_isUnit {M : Matrix V V K} (hM : M.IsSymm) (u : V → K)
    {lam c : K} (hlam : IsUnit (lam • (1 : Matrix V V K) - M)) (hne : lam - c ≠ 0)
    (hvec : M *ᵥ (1 : V → K) = c • (1 : V → K)) :
    scalarMainFunc M (Matrix.replicateCol Unit (1 : V → K)) (Matrix.replicateCol Unit u) lam
        () () = (∑ v : V, u v) / (lam - c) ∧
      scalarMainFunc M (Matrix.replicateCol Unit u) (Matrix.replicateCol Unit (1 : V → K)) lam
        () () = (∑ v : V, u v) / (lam - c) := by
  have heig : (lam • (1 : Matrix V V K) - M) *ᵥ (1 : V → K) = (lam - c) • (1 : V → K) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvec, sub_smul]
  have hW : (lam • (1 : Matrix V V K) - M) *
      Matrix.replicateCol Unit ((lam - c)⁻¹ • (1 : V → K)) =
      Matrix.replicateCol Unit (1 : V → K) := by
    ext v ⟨⟩; have hv := congrFun heig v
    simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply] at hv ⊢
    rw [← Finset.sum_mul, show (∑ x : V, (lam • (1 : Matrix V V K) - M) v x) = lam - c from by
      simpa [Matrix.mulVec, dotProduct] using hv, mul_one, mul_inv_cancel₀ hne]
  have hleft : scalarMainFunc M (Matrix.replicateCol Unit (1 : V → K))
      (Matrix.replicateCol Unit u) lam () () = (∑ v : V, u v) / (lam - c) := by
    rw [scalarMainFunc_eq_mul_of_isUnit hlam hW, Matrix.mul_apply]
    simp [Matrix.transpose_apply, ← Finset.sum_mul, div_eq_mul_inv]
  have hinvT : ((lam • (1 : Matrix V V K) - M)⁻¹)ᵀ = (lam • (1 : Matrix V V K) - M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hM.eq]
  have htr : scalarMainFunc M (Matrix.replicateCol Unit u) (Matrix.replicateCol Unit (1 : V → K))
      lam () () =
      scalarMainFunc M (Matrix.replicateCol Unit (1 : V → K)) (Matrix.replicateCol Unit u)
        lam () () := by
    change _ = ((scalarMainFunc M (Matrix.replicateCol Unit (1 : V → K))
      (Matrix.replicateCol Unit u) lam)ᵀ) () ()
    simp only [scalarMainFunc_def, Matrix.transpose_mul, Matrix.transpose_transpose, hinvT,
      Matrix.mul_assoc]
  exact ⟨hleft, htr.trans hleft⟩

private lemma ratMainFunc_col_one {M : Matrix V V K} (hM : M.IsSymm) (S : Set V)
    [DecidablePred (· ∈ S)] {c : K}
    (hvec : (M.map (RatFunc.C : K →+* RatFunc K)) *ᵥ (1 : V → RatFunc K) =
      (RatFunc.C : K →+* RatFunc K) c • (1 : V → RatFunc K)) :
    ratMainFunc M (Matrix.replicateCol Unit (1 : V → K))
        (Matrix.replicateCol Unit (charVec S K)) () () =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) /
        ((RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) c) ∧
    ratMainFunc M (Matrix.replicateCol Unit (charVec S K))
        (Matrix.replicateCol Unit (1 : V → K)) () () =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) /
        ((RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) c) := by
  have hne : (RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) c ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)
  have hcol1 : (Matrix.replicateCol Unit (1 : V → K)).map (RatFunc.C : K →+* RatFunc K) =
      Matrix.replicateCol Unit (1 : V → RatFunc K) := by ext v ⟨⟩; simp
  have hcolS : (Matrix.replicateCol Unit (charVec S K)).map (RatFunc.C : K →+* RatFunc K) =
      Matrix.replicateCol Unit (charVec S (RatFunc K)) := by
    ext v ⟨⟩; by_cases hv : v ∈ S <;> simp [hv]
  have hsym : (M.map (RatFunc.C : K →+* RatFunc K)).IsSymm := by
    ext u v; simp [Matrix.transpose_apply, hM.apply u v]
  have hsum : (∑ v : V, charVec S (RatFunc K) v) =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) := by
    simp_rw [charVec_apply S (RatFunc K), Finset.sum_boole, map_natCast]
  simpa only [ratMainFunc_def, hcol1, hcolS, ← scalarMainFunc_def, hsum] using
    scalarMainFunc_col_one_of_isUnit hsym (charVec S (RatFunc K)) (isUnit_ratFuncCharmatrix M)
      hne hvec

/-- Scalar main function between `1` and `charVec S K` for `U(G)|_{δ=0}` on an `r`-regular graph.
-/
theorem scalarMainFunc_charVec_univ_of_isRegular (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : G.IsRegularOfDegree r) (S : Set V) [DecidablePred (· ∈ S)] (α β γ lam : K)
    (hlam : IsUnit (lam • (1 : Matrix V V K) - universalAdjMatrix G α β γ 0))
    (hne : lam - (α * r + β + γ * Fintype.card V) ≠ 0) :
    scalarMainFunc (universalAdjMatrix G α β γ 0) (Matrix.replicateCol Unit (1 : V → K))
        (Matrix.replicateCol Unit (charVec S K)) lam () () =
      ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) /
        (lam - (α * r + β + γ * Fintype.card V)) ∧
      scalarMainFunc (universalAdjMatrix G α β γ 0) (Matrix.replicateCol Unit (charVec S K))
        (Matrix.replicateCol Unit (1 : V → K)) lam () () =
      ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) /
        (lam - (α * r + β + γ * Fintype.card V)) := by
  have hvec : universalAdjMatrix G α β γ 0 *ᵥ (1 : V → K) =
      (α * r + β + γ * Fintype.card V) • (1 : V → K) := by
    ext v; rw [universalAdjMatrix_mulVec_one_apply, hr v]; simp; ring
  simpa [charVec_apply S K, Finset.sum_boole] using
    scalarMainFunc_col_one_of_isUnit (isSymm_universalAdjMatrix G α β γ 0) (charVec S K)
      hlam hne hvec

/-- Rational main function `1_Sᵀ (X I - U(G)|_{δ=0})⁻¹ 1_n = |S| / (X - (α r + β + γ n))` on an
`r`-regular graph `G`. -/
theorem ratMainFunc_charVec_univ_of_isRegular (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : G.IsRegularOfDegree r) (S : Set V) [DecidablePred (· ∈ S)] (α β γ : K) :
    ratMainFunc (universalAdjMatrix G α β γ 0) (Matrix.replicateCol Unit (1 : V → K))
        (Matrix.replicateCol Unit (charVec S K)) () () =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) /
        ((RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K)
          (α * r + β + γ * Fintype.card V)) :=
  (ratMainFunc_col_one (isSymm_universalAdjMatrix G α β γ 0) S (by
    rw [universalAdjMatrix_map_C]; ext v
    rw [universalAdjMatrix_mulVec_one_apply, hr v]; simp [map_add, map_mul]; ring)).1

/-- Rational main function `1_nᵀ (X I - U(G)|_{δ=0})⁻¹ 1_S = |S| / (X - (α r + β + γ n))` on an
`r`-regular graph `G`. -/
theorem ratMainFunc_univ_charVec_of_isRegular (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : G.IsRegularOfDegree r) (S : Set V) [DecidablePred (· ∈ S)] (α β γ : K) :
    ratMainFunc (universalAdjMatrix G α β γ 0) (Matrix.replicateCol Unit (charVec S K))
        (Matrix.replicateCol Unit (1 : V → K)) () () =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S).card : K) /
        ((RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K)
          (α * r + β + γ * Fintype.card V)) :=
  (ratMainFunc_col_one (isSymm_universalAdjMatrix G α β γ 0) S (by
    rw [universalAdjMatrix_map_C]; ext v
    rw [universalAdjMatrix_mulVec_one_apply, hr v]; simp [map_add, map_mul]; ring)).2

/-- Scalar main function for `U(G)|_{α = -δ}` when `S₁ = Set.univ`. -/
theorem scalarMainFunc_charVec_univ_of_alpha_neg_delta (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ : Set V} (hS₁ : S₁ = Set.univ) (S₂ : Set V) [DecidablePred (· ∈ S₂)] (β γ δ lam : K)
    (hlam : IsUnit (lam • (1 : Matrix V V K) - universalAdjMatrix G (-δ) β γ δ))
    (hne : lam - (β + γ * Fintype.card V) ≠ 0) :
    scalarMainFunc (universalAdjMatrix G (-δ) β γ δ) (Matrix.replicateCol Unit (charVec S₁ K))
        (Matrix.replicateCol Unit (charVec S₂ K)) lam () () =
      ((Finset.univ.filter fun v : V ↦ v ∈ S₂).card : K) / (lam - (β + γ * Fintype.card V)) := by
  subst hS₁; rw [charVec_univ]
  have hvec : universalAdjMatrix G (-δ) β γ δ *ᵥ (1 : V → K) =
      (β + γ * Fintype.card V) • (1 : V → K) := by
    ext v; rw [universalAdjMatrix_mulVec_one_apply]; simp
  simpa [charVec_apply S₂ K, Finset.sum_boole] using
    (scalarMainFunc_col_one_of_isUnit (isSymm_universalAdjMatrix G (-δ) β γ δ) (charVec S₂ K)
      hlam hne hvec).1

/-- Scalar main function for `U(G)|_{α = -δ}` when `S₂ = Set.univ`. -/
theorem scalarMainFunc_univ_charVec_of_alpha_neg_delta (G : SimpleGraph V) [DecidableRel G.Adj]
    (S₁ : Set V) [DecidablePred (· ∈ S₁)] {S₂ : Set V} (hS₂ : S₂ = Set.univ) (β γ δ lam : K)
    (hlam : IsUnit (lam • (1 : Matrix V V K) - universalAdjMatrix G (-δ) β γ δ))
    (hne : lam - (β + γ * Fintype.card V) ≠ 0) :
    scalarMainFunc (universalAdjMatrix G (-δ) β γ δ) (Matrix.replicateCol Unit (charVec S₁ K))
        (Matrix.replicateCol Unit (charVec S₂ K)) lam () () =
      ((Finset.univ.filter fun v : V ↦ v ∈ S₁).card : K) / (lam - (β + γ * Fintype.card V)) := by
  subst hS₂; rw [charVec_univ]
  have hvec : universalAdjMatrix G (-δ) β γ δ *ᵥ (1 : V → K) =
      (β + γ * Fintype.card V) • (1 : V → K) := by
    ext v; rw [universalAdjMatrix_mulVec_one_apply]; simp
  simpa [charVec_apply S₁ K, Finset.sum_boole] using
    (scalarMainFunc_col_one_of_isUnit (isSymm_universalAdjMatrix G (-δ) β γ δ) (charVec S₁ K)
      hlam hne hvec).2

/-- Rational main function for `U(G)|_{α = -δ}` when `S₁ = Set.univ`. -/
theorem ratMainFunc_charVec_univ_of_alpha_neg_delta (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ : Set V} (hS₁ : S₁ = Set.univ) (S₂ : Set V) [DecidablePred (· ∈ S₂)] (β γ δ : K) :
    ratMainFunc (universalAdjMatrix G (-δ) β γ δ) (Matrix.replicateCol Unit (charVec S₁ K))
        (Matrix.replicateCol Unit (charVec S₂ K)) () () =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S₂).card : K) /
        ((RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) (β + γ * Fintype.card V)) := by
  subst hS₁; rw [charVec_univ]
  exact (ratMainFunc_col_one (isSymm_universalAdjMatrix G (-δ) β γ δ) S₂ (by
    rw [universalAdjMatrix_map_C]; ext v
    rw [universalAdjMatrix_mulVec_one_apply]; simp [map_add, map_mul])).1

/-- Rational main function for `U(G)|_{α = -δ}` when `S₂ = Set.univ`. -/
theorem ratMainFunc_univ_charVec_of_alpha_neg_delta (G : SimpleGraph V) [DecidableRel G.Adj]
    (S₁ : Set V) [DecidablePred (· ∈ S₁)] {S₂ : Set V} (hS₂ : S₂ = Set.univ) (β γ δ : K) :
    ratMainFunc (universalAdjMatrix G (-δ) β γ δ) (Matrix.replicateCol Unit (charVec S₁ K))
        (Matrix.replicateCol Unit (charVec S₂ K)) () () =
      (RatFunc.C : K →+* RatFunc K) ((Finset.univ.filter fun v : V ↦ v ∈ S₁).card : K) /
        ((RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) (β + γ * Fintype.card V)) := by
  subst hS₂; rw [charVec_univ]
  exact (ratMainFunc_col_one (isSymm_universalAdjMatrix G (-δ) β γ δ) S₁ (by
    rw [universalAdjMatrix_map_C]; ext v
    rw [universalAdjMatrix_mulVec_one_apply]; simp [map_add, map_mul])).2

end MainCorollary

/-! ### 5. Cospectrality criteria and infinite cospectral families -/

section CospectralGenJoin

/-- Two square matrices are **cospectral** (`AreMatrixCospectral`) iff their charpolys agree. -/
def AreMatrixCospectral {U W R : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [CommRing R] (M₁ : Matrix U U R) (M₂ : Matrix W W R) : Prop := M₁.charpoly = M₂.charpoly

theorem areMatrixCospectral_def {U W R : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] [CommRing R] (M₁ : Matrix U U R) (M₂ : Matrix W W R) :
    AreMatrixCospectral M₁ M₂ = (M₁.charpoly = M₂.charpoly) := by rfl

theorem areMatrixCospectral_iff {U W R : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] [CommRing R] {M₁ : Matrix U U R} {M₂ : Matrix W W R} :
    AreMatrixCospectral M₁ M₂ ↔ M₁.charpoly = M₂.charpoly := by rfl

@[simp] theorem areMatrixCospectral_adj_iff {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (G : SimpleGraph U) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreMatrixCospectral (G.adjMatrix ℝ) (H.adjMatrix ℝ) ↔ G.AreCospectral H := by
  rw [areMatrixCospectral_def, SimpleGraph.areCospectral_def]

theorem AreMatrixCospectral.refl {U R : Type*} [Fintype U] [DecidableEq U] [CommRing R]
    (M : Matrix U U R) : AreMatrixCospectral M M := by rw [areMatrixCospectral_def]

@[symm] theorem AreMatrixCospectral.symm {U W R : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] [CommRing R] {M₁ : Matrix U U R} {M₂ : Matrix W W R}
    (h : AreMatrixCospectral M₁ M₂) : AreMatrixCospectral M₂ M₁ := by
  rw [areMatrixCospectral_def] at h ⊢; exact h.symm

@[trans] theorem AreMatrixCospectral.trans {U W Z R : Type*} [Fintype U] [Fintype W] [Fintype Z]
    [DecidableEq U] [DecidableEq W] [DecidableEq Z] [CommRing R] {M₁ : Matrix U U R}
    {M₂ : Matrix W W R} {M₃ : Matrix Z Z R} (h₁ : AreMatrixCospectral M₁ M₂)
    (h₂ : AreMatrixCospectral M₂ M₃) : AreMatrixCospectral M₁ M₃ := by
  rw [areMatrixCospectral_def] at h₁ h₂ ⊢; exact h₁.trans h₂

theorem AreMatrixCospectral.card_eq {U W R : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] [CommRing R] [Nontrivial R] {M₁ : Matrix U U R} {M₂ : Matrix W W R}
    (h : AreMatrixCospectral M₁ M₂) : Fintype.card U = Fintype.card W := by
  rw [areMatrixCospectral_def] at h
  simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h

private lemma areMatrixCospectral_of_ratFunc_det {U W K : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Field K] {M₁ : Matrix U U K} {M₂ : Matrix W W K}
    (hdet : ((RatFunc.X : RatFunc K) • (1 : Matrix U U (RatFunc K)) -
        M₁.map (RatFunc.C : K →+* RatFunc K)).det =
      ((RatFunc.X : RatFunc K) • (1 : Matrix W W (RatFunc K)) -
        M₂.map (RatFunc.C : K →+* RatFunc K)).det) : AreMatrixCospectral M₁ M₂ := by
  rw [det_ratFuncCharmatrix, det_ratFuncCharmatrix] at hdet
  exact IsFractionRing.injective K[X] (RatFunc K) hdet

private lemma ratMainFuncDiag_genJoinLMatrix_entry {Z : Type*} [Fintype Z] [DecidableEq Z]
    (N : Matrix Z Z ℝ) (T : Set Z) (a b : Fin 2) :
    ratMainFuncDiag N (genJoinLMatrix T ℝ) a b = ratMainFunc N
      (Matrix.replicateCol Unit (if b = 0 then (1 : Z → ℝ) else charVec T ℝ))
      (Matrix.replicateCol Unit (if a = 0 then (1 : Z → ℝ) else charVec T ℝ)) () () := by
  change ratMainFunc _ _ _ a b = _; rw [ratMainFunc_def, ratMainFunc_def, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg₂ (· * ·) ?_ rfl
    fin_cases a <;> by_cases hu : u ∈ T <;> simp [hu]
  · fin_cases b <;> by_cases hv : v ∈ T <;> simp [hv]

private lemma ratMainFuncDiag_genJoinLMatrix_of_regular {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (G : SimpleGraph V) (G' : SimpleGraph V')
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (S : Set V) (S' : Set V')
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S')] {r : ℕ}
    (hr : G.IsRegularOfDegree r) (hr' : G'.IsRegularOfDegree r)
    (hn : Fintype.card V = Fintype.card V')
    (hc : (Finset.univ.filter fun u : V ↦ u ∈ S).card =
      (Finset.univ.filter fun u : V' ↦ u ∈ S').card) (α β γ : ℝ)
    (hdiag : ratMainFuncDiag (universalAdjMatrix G α β γ 0)
        (Matrix.replicateCol Unit (charVec S ℝ)) =
      ratMainFuncDiag (universalAdjMatrix G' α β γ 0)
        (Matrix.replicateCol Unit (charVec S' ℝ))) :
    ratMainFuncDiag (universalAdjMatrix G α β γ 0) (genJoinLMatrix S ℝ) =
      ratMainFuncDiag (universalAdjMatrix G' α β γ 0) (genJoinLMatrix S' ℝ) := by
  ext a b; rw [ratMainFuncDiag_genJoinLMatrix_entry, ratMainFuncDiag_genJoinLMatrix_entry]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h10]
  · have h1 := ratMainFunc_charVec_univ_of_isRegular G hr Set.univ α β γ
    have h2 := ratMainFunc_charVec_univ_of_isRegular G' hr' Set.univ α β γ
    simp only [charVec_univ] at h1 h2
    rw [h1, h2, show (Finset.univ.filter fun v : V ↦ v ∈ (Set.univ : Set V)).card =
      Fintype.card V from by simp, show (Finset.univ.filter fun v : V' ↦
      v ∈ (Set.univ : Set V')).card = Fintype.card V' from by simp, hn]
  · rw [ratMainFunc_univ_charVec_of_isRegular G hr S α β γ,
      ratMainFunc_univ_charVec_of_isRegular G' hr' S' α β γ, hn, hc]
  · rw [ratMainFunc_charVec_univ_of_isRegular G hr S α β γ,
      ratMainFunc_charVec_univ_of_isRegular G' hr' S' α β γ, hn, hc]
  · exact congrFun (congrFun hdiag ()) ()

private lemma areMatrixCospectral_add_smul_one {U W K : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Field K] {M₁ : Matrix U U K} {M₂ : Matrix W W K}
    (h : AreMatrixCospectral M₁ M₂) (c : K) :
    AreMatrixCospectral (M₁ + c • (1 : Matrix U U K)) (M₂ + c • (1 : Matrix W W K)) := by
  have h1 : M₁ + c • (1 : Matrix U U K) = M₁ - Matrix.scalar U (-c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : M₂ + c • (1 : Matrix W W K) = M₂ - Matrix.scalar W (-c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [areMatrixCospectral_def, h1, h2, Matrix.charpoly_sub_scalar, Matrix.charpoly_sub_scalar,
    areMatrixCospectral_iff.mp h]

private lemma ratMainFuncDiag_shift {Z K κ : Type*} [Fintype Z] [DecidableEq Z] [Field K]
    (M : Matrix Z Z K) (E : Matrix Z κ K) (c : K) (ψ : RatFunc K →+* RatFunc K)
    (hC : ∀ r : K, ψ ((RatFunc.C : K →+* RatFunc K) r) = (RatFunc.C : K →+* RatFunc K) r)
    (hX : ψ (RatFunc.X : RatFunc K) =
      (RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) c) :
    ratMainFuncDiag (M + c • (1 : Matrix Z Z K)) E = (ratMainFuncDiag M E).map ψ := by
  let A : Matrix Z Z (RatFunc K) := (RatFunc.X : RatFunc K) • 1 - M.map RatFunc.C
  have hA_map : A.map ψ = (RatFunc.X : RatFunc K) • 1 - (M + c • 1).map RatFunc.C := by
    ext i j; by_cases hij : i = j <;> simp [A, hij, hC, hX]; ring
  have hinv_map : (A.map ψ)⁻¹ = A⁻¹.map ψ := by
    have hmul : A.map ψ * A⁻¹.map ψ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_det_ratFuncCharmatrix M)]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc (A.map ψ)⁻¹ = (A.map ψ)⁻¹ * (A.map ψ * A⁻¹.map ψ) := by rw [hmul, Matrix.mul_one]
      _ = ((A.map ψ)⁻¹ * A.map ψ) * A⁻¹.map ψ := (Matrix.mul_assoc _ _ _).symm
      _ = A⁻¹.map ψ := by
            rw [Matrix.nonsing_inv_mul _ (hA_map ▸ isUnit_det_ratFuncCharmatrix (M + c • 1)),
              Matrix.one_mul]
  have hE : (E.map (RatFunc.C : K →+* RatFunc K)).map ψ = E.map RatFunc.C := by ext i j; simp [hC]
  change ratMainFunc _ _ _ = (ratMainFunc _ _ _).map ψ
  rw [ratMainFunc_def, ← hA_map, hinv_map, ratMainFunc_def, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, hE]

private lemma ratMainFuncDiag_add_smul_one_eq {U W K κ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Field K] {M₁ : Matrix U U K} {M₂ : Matrix W W K}
    {E₁ : Matrix U κ K} {E₂ : Matrix W κ K}
    (h : ratMainFuncDiag M₁ E₁ = ratMainFuncDiag M₂ E₂) (c : K) :
    ratMainFuncDiag (M₁ + c • (1 : Matrix U U K)) E₁ =
      ratMainFuncDiag (M₂ + c • (1 : Matrix W W K)) E₂ := by
  let σ : K[X] →+* K[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C c)
  let τ : K[X] →+* K[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C c)
  have hστ : ∀ p : K[X], τ (σ p) = p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      simp only [σ, τ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X]
      simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hinj : Function.Injective ((algebraMap K[X] (RatFunc K)).comp σ) :=
    (IsFractionRing.injective K[X] (RatFunc K)).comp fun p q hpq ↦ by rw [← hστ p, ← hστ q, hpq]
  let ψ : RatFunc K →+* RatFunc K := IsFractionRing.lift hinj
  have hC (r : K) : ψ ((RatFunc.C : K →+* RatFunc K) r) = (RatFunc.C : K →+* RatFunc K) r := by
    rw [← RatFunc.algebraMap_C]; exact (IsFractionRing.lift_algebraMap hinj _).trans
      (by simp [σ, RatFunc.algebraMap_C])
  have hX : ψ (RatFunc.X : RatFunc K) =
      (RatFunc.X : RatFunc K) - (RatFunc.C : K →+* RatFunc K) c := by
    rw [← RatFunc.algebraMap_X]; exact (IsFractionRing.lift_algebraMap hinj _).trans
      (by simp [σ, RatFunc.algebraMap_X, RatFunc.algebraMap_C])
  rw [ratMainFuncDiag_shift M₁ E₁ c ψ hC hX, ratMainFuncDiag_shift M₂ E₂ c ψ hC hX, h]

private lemma genJoinDegShift_of_univ {ι : Type*} {V : ι → Type*} [Fintype ι]
    [∀ l, Fintype (V l)] (H : SimpleGraph ι) [DecidableRel H.Adj] (T : ∀ i, Set (V i))
    [∀ i, DecidablePred (· ∈ T i)] (hT : ∀ i, T i = Set.univ) (i : ι) [DecidableEq (V i)] :
    genJoinDegShift H T i ℝ =
      (∑ l : ι, if H.Adj i l then (Fintype.card (V l) : ℝ) else 0) •
        (1 : Matrix (V i) (V i) ℝ) := by
  ext u v; by_cases huv : u = v <;> simp [genJoinDegShift_def, huv, hT]

section JoinCosp
variable {ι : Type*} {V V' : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
  (H : SimpleGraph ι) (G : ∀ i, SimpleGraph (V i)) (G' : ∀ i, SimpleGraph (V' i))
  (S : ∀ i, Set (V i)) (S' : ∀ i, Set (V' i)) [∀ i, DecidableRel (G i).Adj]
  [∀ i, DecidableRel (G' i).Adj] [DecidableRel (hGenJoin H G S).Adj]
  [DecidableRel (hGenJoin H G' S').Adj]

/-- Universal cospectrality of `hGenJoin` from cospectrality and matching `genJoinLMatrix` main
functions of the shifted diagonal blocks `U(G_i) + δ D_i`. -/
theorem hGenJoin_areCospectral_universal_repaired [DecidableRel H.Adj]
    [∀ i, DecidablePred (· ∈ S i)] [∀ i, DecidablePred (· ∈ S' i)] (α β γ δ : ℝ)
    (hcos : ∀ i, AreMatrixCospectral
      (universalAdjMatrix (G i) α β γ δ + δ • genJoinDegShift H S i ℝ)
      (universalAdjMatrix (G' i) α β γ δ + δ • genJoinDegShift H S' i ℝ))
    (hdiag : ∀ i,
      ratMainFuncDiag (universalAdjMatrix (G i) α β γ δ + δ • genJoinDegShift H S i ℝ)
        (genJoinLMatrix (S i) ℝ) =
      ratMainFuncDiag (universalAdjMatrix (G' i) α β γ δ + δ • genJoinDegShift H S' i ℝ)
        (genJoinLMatrix (S' i) ℝ)) :
    AreMatrixCospectral (universalAdjMatrix (hGenJoin H G S) α β γ δ)
      (universalAdjMatrix (hGenJoin H G' S') α β γ δ) := by
  refine areMatrixCospectral_of_ratFunc_det ?_
  rw [hGenJoin_universal_ratFunc_det H G S α β γ δ,
    hGenJoin_universal_ratFunc_det H G' S' α β γ δ]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦
      congrArg (algebraMap ℝ[X] (RatFunc ℝ)) (areMatrixCospectral_iff.mp (hcos i))
  · congr 1; rw [genJoinTildeRat_def, genJoinTildeRat_def]
    congr 2; congr 1; funext i; exact hdiag i

/-- Universal cospectrality of `hGenJoin` when `δ = 0`. -/
theorem hGenJoin_areCospectral_universal_of_delta_zero (α β γ : ℝ)
    (hcos : ∀ i, AreMatrixCospectral (universalAdjMatrix (G i) α β γ 0)
      (universalAdjMatrix (G' i) α β γ 0))
    (hdiag : ∀ i,
      ratMainFuncDiag (universalAdjMatrix (G i) α β γ 0) (genJoinLMatrix (S i) ℝ) =
      ratMainFuncDiag (universalAdjMatrix (G' i) α β γ 0) (genJoinLMatrix (S' i) ℝ)) :
    AreMatrixCospectral (universalAdjMatrix (hGenJoin H G S) α β γ 0)
      (universalAdjMatrix (hGenJoin H G' S') α β γ 0) := by
  classical
  exact hGenJoin_areCospectral_universal_repaired H G G' S S' α β γ 0
    (fun i ↦ by simpa using hcos i) (fun i ↦ by simpa using hdiag i)

/-- Adjacency cospectrality of `hGenJoin` from component cospectrality and matching `charVec`
main functions, without regularity or subset-cardinality hypotheses. -/
theorem hGenJoin_areCospectral_adj_of_ratMainFunc (hcos : ∀ i, (G i).AreCospectral (G' i))
    (hdiag : ∀ i,
      ratMainFuncDiag ((G i).adjMatrix ℝ) (Matrix.replicateCol Unit (charVec (S i) ℝ)) =
      ratMainFuncDiag ((G' i).adjMatrix ℝ) (Matrix.replicateCol Unit (charVec (S' i) ℝ))) :
    (hGenJoin H G S).AreCospectral (hGenJoin H G' S') := by
  classical
  rw [← areMatrixCospectral_adj_iff]
  refine areMatrixCospectral_of_ratFunc_det ?_
  rw [hGenJoin_adjMatrix H G S ℝ, hGenJoin_adjMatrix H G' S' ℝ,
    blockWeightJoin_det_ratFunc, blockWeightJoin_det_ratFunc]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦
      congrArg (algebraMap ℝ[X] (RatFunc ℝ)) ((SimpleGraph.areCospectral_def _ _).mp (hcos i))
  · congr 1; rw [blockWeightJoinTildeRat_def, blockWeightJoinTildeRat_def]
    congr 2; congr 1; funext i; exact hdiag i

/-- Adjacency cospectrality of `hGenJoin` for `r i`-regular cospectral components with
`|S i| = |S' i|` and matching `charVec` adjacency main functions. -/
theorem hGenJoin_areCospectral_adj [∀ i, DecidablePred (· ∈ S i)] [∀ i, DecidablePred (· ∈ S' i)]
    (r : ι → ℕ) (hreg : ∀ i, (G i).IsRegularOfDegree (r i))
    (hreg' : ∀ i, (G' i).IsRegularOfDegree (r i)) (hcos : ∀ i, (G i).AreCospectral (G' i))
    (hcard : ∀ i, (Finset.univ.filter fun u : V i ↦ u ∈ S i).card =
      (Finset.univ.filter fun u : V' i ↦ u ∈ S' i).card)
    (hdiag : ∀ i,
      ratMainFuncDiag ((G i).adjMatrix ℝ) (Matrix.replicateCol Unit (charVec (S i) ℝ)) =
      ratMainFuncDiag ((G' i).adjMatrix ℝ) (Matrix.replicateCol Unit (charVec (S' i) ℝ))) :
    (hGenJoin H G S).AreCospectral (hGenJoin H G' S') := by
  rw [← areMatrixCospectral_adj_iff, ← universalAdjMatrix_adj (hGenJoin H G S) ℝ,
    ← universalAdjMatrix_adj (hGenJoin H G' S') ℝ]
  exact hGenJoin_areCospectral_universal_of_delta_zero H G G' S S' 1 0 0
    (fun i ↦ by simpa [universalAdjMatrix_adj] using (areMatrixCospectral_adj_iff _ _).mpr (hcos i))
    (fun i ↦ ratMainFuncDiag_genJoinLMatrix_of_regular (G i) (G' i) (S i) (S' i)
      (hreg i) (hreg' i) (hcos i).card_eq (hcard i) 1 0 0 (by simpa using hdiag i))

/-- Seidel cospectrality of `hGenJoin` for `r i`-regular Seidel-cospectral components with
`|S i| = |S' i|` and matching `charVec` Seidel main functions. -/
theorem hGenJoin_areCospectral_seidel [∀ i, DecidablePred (· ∈ S i)]
    [∀ i, DecidablePred (· ∈ S' i)] (r : ι → ℕ) (hreg : ∀ i, (G i).IsRegularOfDegree (r i))
    (hreg' : ∀ i, (G' i).IsRegularOfDegree (r i))
    (hcos : ∀ i, AreMatrixCospectral ((G i).seidelMatrix ℝ) ((G' i).seidelMatrix ℝ))
    (hcard : ∀ i, (Finset.univ.filter fun u : V i ↦ u ∈ S i).card =
      (Finset.univ.filter fun u : V' i ↦ u ∈ S' i).card)
    (hdiag : ∀ i,
      ratMainFuncDiag ((G i).seidelMatrix ℝ) (Matrix.replicateCol Unit (charVec (S i) ℝ)) =
      ratMainFuncDiag ((G' i).seidelMatrix ℝ) (Matrix.replicateCol Unit (charVec (S' i) ℝ))) :
    AreMatrixCospectral ((hGenJoin H G S).seidelMatrix ℝ)
      ((hGenJoin H G' S').seidelMatrix ℝ) := by
  classical
  rw [← universalAdjMatrix_seidel (hGenJoin H G S) ℝ,
    ← universalAdjMatrix_seidel (hGenJoin H G' S') ℝ]
  exact hGenJoin_areCospectral_universal_of_delta_zero H G G' S S' (-2) (-1) 1
    (fun i ↦ by simpa [universalAdjMatrix_seidel] using hcos i)
    (fun i ↦ ratMainFuncDiag_genJoinLMatrix_of_regular (G i) (G' i) (S i) (S' i)
      (hreg i) (hreg' i) (hcos i).card_eq (hcard i) (-2) (-1) 1 (by simpa using hdiag i))

/-- Laplacian cospectrality of `hGenJoin` from cospectrality and matching `charVec` main
functions of the shifted blocks `L(G_i) + D_i`. -/
theorem hGenJoin_areCospectral_lap_repaired [DecidableRel H.Adj]
    [∀ i, DecidablePred (· ∈ S i)] [∀ i, DecidablePred (· ∈ S' i)]
    (hcos : ∀ i, AreMatrixCospectral
      ((G i).lapMatrix ℝ + genJoinDegShift H S i ℝ)
      ((G' i).lapMatrix ℝ + genJoinDegShift H S' i ℝ))
    (hdiag : ∀ i,
      ratMainFuncDiag ((G i).lapMatrix ℝ + genJoinDegShift H S i ℝ)
        (Matrix.replicateCol Unit (charVec (S i) ℝ)) =
      ratMainFuncDiag ((G' i).lapMatrix ℝ + genJoinDegShift H S' i ℝ)
        (Matrix.replicateCol Unit (charVec (S' i) ℝ))) :
    AreMatrixCospectral ((hGenJoin H G S).lapMatrix ℝ) ((hGenJoin H G' S').lapMatrix ℝ) := by
  refine areMatrixCospectral_of_ratFunc_det ?_
  rw [← universalAdjMatrix_lap (hGenJoin H G S) ℝ, ← universalAdjMatrix_lap (hGenJoin H G' S') ℝ,
    hGenJoin_universalAdjMatrix_gamma_zero H G S (-1) 0 1,
    hGenJoin_universalAdjMatrix_gamma_zero H G' S' (-1) 0 1,
    blockWeightJoin_det_ratFunc, blockWeightJoin_det_ratFunc]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ congrArg (algebraMap ℝ[X] (RatFunc ℝ))
      (by simpa [universalAdjMatrix_lap] using areMatrixCospectral_iff.mp (hcos i))
  · congr 1; rw [blockWeightJoinTildeRat_def, blockWeightJoinTildeRat_def]
    congr 2; congr 1; funext i; simpa [universalAdjMatrix_lap] using hdiag i

/-- Laplacian cospectrality of `hGenJoin` when `S_i = Set.univ` and `S'_i = Set.univ`. -/
theorem hGenJoin_areCospectral_lap_of_univ (hS : ∀ i, S i = Set.univ)
    (hS' : ∀ i, S' i = Set.univ)
    (hcos : ∀ i, AreMatrixCospectral ((G i).lapMatrix ℝ) ((G' i).lapMatrix ℝ)) :
    AreMatrixCospectral ((hGenJoin H G S).lapMatrix ℝ) ((hGenJoin H G' S').lapMatrix ℝ) := by
  classical
  let w : ι → ℝ := fun i ↦ ∑ l : ι, if H.Adj i l then (Fintype.card (V l) : ℝ) else 0
  have hw (i) : genJoinDegShift H S i ℝ = w i • (1 : Matrix (V i) (V i) ℝ) :=
    genJoinDegShift_of_univ H S hS i
  have hw' (i) : genJoinDegShift H S' i ℝ = w i • (1 : Matrix (V' i) (V' i) ℝ) := by
    simpa [w, fun l ↦ (hcos l).card_eq] using genJoinDegShift_of_univ H S' hS' i
  refine hGenJoin_areCospectral_lap_repaired H G G' S S'
    (fun i ↦ by rw [hw i, hw' i]; exact areMatrixCospectral_add_smul_one (hcos i) (w i))
    fun i ↦ ?_
  rw [hw i, hw' i, hS i, hS' i, charVec_univ, charVec_univ]
  refine ratMainFuncDiag_add_smul_one_eq ?_ (w i)
  ext ⟨⟩ ⟨⟩
  have h1 : ratMainFunc ((G i).lapMatrix ℝ) (Matrix.replicateCol Unit (1 : V i → ℝ))
      (Matrix.replicateCol Unit (1 : V i → ℝ)) () () =
      (RatFunc.C : ℝ →+* RatFunc ℝ) (Fintype.card (V i) : ℝ) / (RatFunc.X : RatFunc ℝ) := by
    simpa [universalAdjMatrix_lap] using
      ratMainFunc_charVec_univ_of_alpha_neg_delta (G i) rfl (Set.univ : Set (V i)) 0 0 (1 : ℝ)
  have h2 : ratMainFunc ((G' i).lapMatrix ℝ) (Matrix.replicateCol Unit (1 : V' i → ℝ))
      (Matrix.replicateCol Unit (1 : V' i → ℝ)) () () =
      (RatFunc.C : ℝ →+* RatFunc ℝ) (Fintype.card (V' i) : ℝ) / (RatFunc.X : RatFunc ℝ) := by
    simpa [universalAdjMatrix_lap] using
      ratMainFunc_charVec_univ_of_alpha_neg_delta (G' i) rfl (Set.univ : Set (V' i)) 0 0 (1 : ℝ)
  change ratMainFunc _ _ _ () () = ratMainFunc _ _ _ () ()
  rw [h1, h2, (hcos i).card_eq]

/-- Universal cospectrality of `hGenJoin` when `S_i = Set.univ` and `S'_i = Set.univ`. -/
theorem hGenJoin_areCospectral_universal_of_univ (α β γ δ : ℝ) (hS : ∀ i, S i = Set.univ)
    (hS' : ∀ i, S' i = Set.univ)
    (hcos : ∀ i, AreMatrixCospectral (universalAdjMatrix (G i) α β γ δ)
      (universalAdjMatrix (G' i) α β γ δ))
    (hdiag : ∀ i,
      ratMainFuncDiag (universalAdjMatrix (G i) α β γ δ) (genJoinLMatrix (S i) ℝ) =
      ratMainFuncDiag (universalAdjMatrix (G' i) α β γ δ) (genJoinLMatrix (S' i) ℝ)) :
    AreMatrixCospectral (universalAdjMatrix (hGenJoin H G S) α β γ δ)
      (universalAdjMatrix (hGenJoin H G' S') α β γ δ) := by
  classical
  let w : ι → ℝ := fun i ↦ ∑ l : ι, if H.Adj i l then (Fintype.card (V l) : ℝ) else 0
  have hw (i) : δ • genJoinDegShift H S i ℝ = (δ * w i) • (1 : Matrix (V i) (V i) ℝ) := by
    rw [genJoinDegShift_of_univ H S hS i, smul_smul]
  have hw' (i) : δ • genJoinDegShift H S' i ℝ = (δ * w i) • (1 : Matrix (V' i) (V' i) ℝ) := by
    rw [genJoinDegShift_of_univ H S' hS' i, smul_smul]; simp [w, fun l ↦ (hcos l).card_eq]
  exact hGenJoin_areCospectral_universal_repaired H G G' S S' α β γ δ
    (fun i ↦ by rw [hw i, hw' i]; exact areMatrixCospectral_add_smul_one (hcos i) (δ * w i))
    (fun i ↦ by rw [hw i, hw' i]; exact ratMainFuncDiag_add_smul_one_eq (hdiag i) (δ * w i))

end JoinCosp

/-- Infinite family construction lifting a single cospectral regular pair `(G₀, S₀), (G'₀, S'₀)`
across `SimpleGraph.completeGraph (Fin (k + 1))`. -/
theorem infinite_cospectral_family_of_hGenJoin {V₀ V'₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype V'₀] [DecidableEq V'₀] [Nonempty V₀] (G₀ : SimpleGraph V₀) (G'₀ : SimpleGraph V'₀)
    [DecidableRel G₀.Adj] [DecidableRel G'₀.Adj] (S₀ : Set V₀) (S'₀ : Set V'₀)
    [DecidablePred (· ∈ S₀)] [DecidablePred (· ∈ S'₀)] (r : ℕ)
    (hreg : G₀.IsRegularOfDegree r) (hreg' : G'₀.IsRegularOfDegree r)
    (hcos : G₀.AreCospectral G'₀)
    (hcard : (Finset.univ.filter fun u : V₀ ↦ u ∈ S₀).card =
      (Finset.univ.filter fun u : V'₀ ↦ u ∈ S'₀).card)
    (hdiag : ratMainFuncDiag (G₀.adjMatrix ℝ) (Matrix.replicateCol Unit (charVec S₀ ℝ)) =
      ratMainFuncDiag (G'₀.adjMatrix ℝ) (Matrix.replicateCol Unit (charVec S'₀ ℝ))) :
    (∀ k : ℕ,
      (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)).AreCospectral
        (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ G'₀) (fun _ ↦ S'₀))) ∧
    (∀ k : ℕ, Fintype.card (Σ _ : Fin (k + 1), V₀) = (k + 1) * Fintype.card V₀) ∧
    (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      IsEmpty ((hGenJoin (SimpleGraph.completeGraph (Fin (k₁ + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)) ≃g
        (hGenJoin (SimpleGraph.completeGraph (Fin (k₂ + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)))) := by
  refine ⟨fun k ↦ hGenJoin_areCospectral_adj (SimpleGraph.completeGraph (Fin (k + 1)))
      (fun _ ↦ G₀) (fun _ ↦ G'₀) (fun _ ↦ S₀) (fun _ ↦ S'₀) (fun _ ↦ r) (fun _ ↦ hreg)
      (fun _ ↦ hreg') (fun _ ↦ hcos) (fun _ ↦ hcard) (fun _ ↦ hdiag),
    fun k ↦ by simp, fun k₁ k₂ hne ↦ ⟨fun e ↦ ?_⟩⟩
  have hc := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hc
  exact hne (Nat.succ_injective (Nat.eq_of_mul_eq_mul_right Fintype.card_pos hc))

private lemma ratMainFuncDiag_sum_elim {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) (w₁ : V₁ → RatFunc ℝ)
    (w₂ : V₂ → RatFunc ℝ)
    (h₁ : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
        (G₁.adjMatrix ℝ).map RatFunc.C) * Matrix.replicateCol Unit w₁ =
      (Matrix.replicateCol Unit u₁).map RatFunc.C)
    (h₂ : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix V₂ V₂ (RatFunc ℝ)) -
        (G₂.adjMatrix ℝ).map RatFunc.C) * Matrix.replicateCol Unit w₂ =
      (Matrix.replicateCol Unit u₂).map RatFunc.C) :
    ratMainFuncDiag ((G₁ ⊕g G₂).adjMatrix ℝ) (Matrix.replicateCol Unit (Sum.elim u₁ u₂)) () () =
      ∑ v : V₁, (RatFunc.C : ℝ →+* RatFunc ℝ) (u₁ v) * w₁ v +
        ∑ v : V₂, (RatFunc.C : ℝ →+* RatFunc ℝ) (u₂ v) * w₂ v := by
  have hsum : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) (RatFunc ℝ)) -
        ((G₁ ⊕g G₂).adjMatrix ℝ).map RatFunc.C) * Matrix.replicateCol Unit (Sum.elim w₁ w₂) =
      (Matrix.replicateCol Unit (Sum.elim u₁ u₂)).map RatFunc.C := by
    ext (v | v) ⟨⟩
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, SimpleGraph.adjMatrix_sum, Matrix.one_apply]
        using congrArg (fun M : Matrix V₁ Unit (RatFunc ℝ) ↦ M v ()) h₁
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, SimpleGraph.adjMatrix_sum, Matrix.one_apply]
        using congrArg (fun M : Matrix V₂ Unit (RatFunc ℝ) ↦ M v ()) h₂
  change ratMainFunc _ _ _ () () = _
  rw [ratMainFunc_def, ← scalarMainFunc_def _ _ _ (RatFunc.X : RatFunc ℝ),
    scalarMainFunc_eq_mul_of_isUnit (isUnit_ratFuncCharmatrix _) hsum, Matrix.mul_apply]
  simp [Fintype.sum_sum_type]

private abbrev witnessG₀ : SimpleGraph ((Fin 1 ⊕ Fin 4) ⊕ (Fin 1 ⊕ Fin 4)) :=
  completeBipartiteGraph (Fin 1) (Fin 4) ⊕g completeBipartiteGraph (Fin 1) (Fin 4)

private abbrev witnessG'₀ : SimpleGraph ((Fin 4 ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin 1)) :=
  (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) ⊕g
    (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))

private def witnessS₀ : Set ((Fin 1 ⊕ Fin 4) ⊕ (Fin 1 ⊕ Fin 4)) :=
  {Sum.inl (Sum.inr 0), Sum.inr (Sum.inr 0)}

private def witnessS'₀ : Set ((Fin 4 ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin 1)) :=
  {Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0)}

private lemma witness_ratMainFunc_eq :
    ratMainFuncDiag (witnessG₀.adjMatrix ℝ) (Matrix.replicateCol Unit (charVec witnessS₀ ℝ)) =
      ratMainFuncDiag (witnessG'₀.adjMatrix ℝ)
        (Matrix.replicateCol Unit (charVec witnessS'₀ ℝ)) := by
  let d : RatFunc ℝ := (RatFunc.X : RatFunc ℝ) * ((RatFunc.X : RatFunc ℝ) ^ 2 - 4)
  have hx : (RatFunc.X : RatFunc ℝ) ≠ 0 := by
    rw [← RatFunc.algebraMap_X]; exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hx2 : (RatFunc.X : RatFunc ℝ) ^ 2 - 4 ≠ 0 := by
    have hp : (RatFunc.X : RatFunc ℝ) ^ 2 - 4 =
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2 - Polynomial.C 4) := by
      rw [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat]
    rw [hp]; exact RatFunc.algebraMap_ne_zero fun h ↦ by
      have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hd : d ≠ 0 := mul_ne_zero hx hx2
  let uStar : Fin 1 ⊕ Fin 4 → ℝ := Sum.elim 0 (fun j : Fin 4 ↦ if j = 0 then 1 else 0)
  let wStar : Fin 1 ⊕ Fin 4 → RatFunc ℝ
    | Sum.inl _ => (RatFunc.X : RatFunc ℝ) / d
    | Sum.inr 0 => ((RatFunc.X : RatFunc ℝ) ^ 2 - 3) / d
    | Sum.inr _ => 1 / d
  let uCycle : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let wCycle : Fin 4 → RatFunc ℝ
    | 0 => ((RatFunc.X : RatFunc ℝ) ^ 2 - 2) / d | 1 => (RatFunc.X : RatFunc ℝ) / d
    | 2 => 2 / d | 3 => (RatFunc.X : RatFunc ℝ) / d
  let uBot : Fin 1 → ℝ := 1
  let wBot : Fin 1 → RatFunc ℝ := fun _ ↦ ((RatFunc.X : RatFunc ℝ) ^ 2 - 4) / d
  have hStar : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix _ _ (RatFunc ℝ)) -
      ((completeBipartiteGraph (Fin 1) (Fin 4)).adjMatrix ℝ).map RatFunc.C) *
        Matrix.replicateCol Unit wStar = (Matrix.replicateCol Unit uStar).map RatFunc.C := by
    ext (i | j) ⟨⟩ <;> simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_four]
    · fin_cases i; simp [SimpleGraph.adjMatrix_apply, wStar, uStar]; field_simp [hd]; ring
    · fin_cases j <;> simp [SimpleGraph.adjMatrix_apply, wStar, uStar] <;> field_simp [hd] <;> ring
  have hCadj (a b : Fin 4) : (SimpleGraph.cycleGraph 4).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
      (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 0 ∨ b = 2)) := by
    rw [SimpleGraph.cycleGraph_adj]; fin_cases a <;> fin_cases b <;> decide
  have hCB : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix _ _ (RatFunc ℝ)) -
      ((SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).adjMatrix ℝ).map RatFunc.C) *
        Matrix.replicateCol Unit (Sum.elim wCycle wBot) =
      (Matrix.replicateCol Unit (Sum.elim uCycle uBot)).map RatFunc.C := by
    ext (i | i) ⟨⟩ <;> fin_cases i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, SimpleGraph.adjMatrix_sum,
        SimpleGraph.adjMatrix_apply, hCadj, wCycle, uCycle, wBot, uBot, Fin.sum_univ_four] <;>
      field_simp [hd] <;> ring
  have hZ : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix _ _ (RatFunc ℝ)) -
      ((SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).adjMatrix ℝ).map RatFunc.C) *
        Matrix.replicateCol Unit (0 : (Fin 4 ⊕ Fin 1) → RatFunc ℝ) =
      (Matrix.replicateCol Unit (0 : (Fin 4 ⊕ Fin 1) → ℝ)).map RatFunc.C := by ext x ⟨⟩; simp
  have hS0 : charVec witnessS₀ ℝ = Sum.elim uStar uStar := by
    ext ((i | j) | (k | l))
    · fin_cases i; simp [witnessS₀, uStar]
    · fin_cases j <;> simp [witnessS₀, uStar]
    · fin_cases k; simp [witnessS₀, uStar]
    · fin_cases l <;> simp [witnessS₀, uStar]
  have hS'0 : charVec witnessS'₀ ℝ = Sum.elim (Sum.elim uCycle uBot) 0 := by
    ext ((i | j) | (k | l))
    · fin_cases i <;> simp [witnessS'₀, uCycle]
    · fin_cases j; simp [witnessS'₀, uBot]
    · fin_cases k <;> simp [witnessS'₀]
    · fin_cases l; simp [witnessS'₀]
  ext ⟨⟩ ⟨⟩
  rw [hS0, hS'0, ratMainFuncDiag_sum_elim _ _ _ _ _ _ hStar hStar,
    ratMainFuncDiag_sum_elim _ _ _ _ _ _ hCB hZ]
  simp [Fintype.sum_sum_type, uStar, wStar, uCycle, wCycle, uBot, wBot]
  field_simp [hd]; ring

/-- Unconditional infinite family of pairwise non-isomorphic cospectral $H$-generalized joins. -/
theorem exists_infinite_noniso_cospectral_hGenJoin_family :
    ∃ (V₀ V'₀ : Type) (_ : Fintype V₀) (_ : DecidableEq V₀) (_ : Fintype V'₀)
      (_ : DecidableEq V'₀) (G₀ : SimpleGraph V₀) (G'₀ : SimpleGraph V'₀)
      (_ : DecidableRel G₀.Adj) (_ : DecidableRel G'₀.Adj) (S₀ : Set V₀) (S'₀ : Set V'₀)
      (_ : DecidablePred (· ∈ S₀)) (_ : DecidablePred (· ∈ S'₀)),
      S₀.Nonempty ∧ S'₀.Nonempty ∧ IsEmpty (G₀ ≃g G'₀) ∧
      (∀ k : ℕ,
        (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)).AreCospectral
          (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ G'₀) (fun _ ↦ S'₀)) ∧
        IsEmpty ((hGenJoin (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)) ≃g
          (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ G'₀) (fun _ ↦ S'₀)))) ∧
      (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
        IsEmpty ((hGenJoin (SimpleGraph.completeGraph (Fin (k₁ + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)) ≃g
          (hGenJoin (SimpleGraph.completeGraph (Fin (k₂ + 1))) (fun _ ↦ G₀) (fun _ ↦ S₀)))) := by
  classical
  have hcos : witnessG₀.AreCospectral witnessG'₀ :=
    SimpleGraph.areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot.sum
      SimpleGraph.areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot
  have hdeg_pos : ∀ v, 0 < witnessG₀.degree v := fun v ↦ by
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    rcases v with (i | j) | (i | j)
    · exact ⟨Sum.inl (Sum.inr 0), by simp [witnessG₀]⟩
    · exact ⟨Sum.inl (Sum.inl 0), by simp [witnessG₀]⟩
    · exact ⟨Sum.inr (Sum.inr 0), by simp [witnessG₀]⟩
    · exact ⟨Sum.inr (Sum.inl 0), by simp [witnessG₀]⟩
  have hdeg_zero : witnessG'₀.degree (Sum.inr (Sum.inr 0)) = 0 := by
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ((_ | _) | (_ | _)) hv <;> rw [SimpleGraph.mem_neighborFinset] at hv
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ hv.symm
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ hv.symm
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ (SimpleGraph.sum_adj_inr.mp hv).symm
    · have := SimpleGraph.sum_adj_inr.mp (SimpleGraph.sum_adj_inr.mp hv); simp at this
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, witnessG₀, witnessG'₀,
    inferInstance, inferInstance, witnessS₀, witnessS'₀, inferInstance, inferInstance,
    ⟨Sum.inl (Sum.inr 0), by simp [witnessS₀]⟩, ⟨Sum.inl (Sum.inl 0), by simp [witnessS'₀]⟩,
    ⟨fun e ↦ ?_⟩, fun k ↦ ⟨hGenJoin_areCospectral_adj_of_ratMainFunc
      (SimpleGraph.completeGraph (Fin (k + 1))) (fun _ ↦ witnessG₀) (fun _ ↦ witnessG'₀)
      (fun _ ↦ witnessS₀) (fun _ ↦ witnessS'₀) (fun _ ↦ hcos) (fun _ ↦ witness_ratMainFunc_eq),
      ⟨fun e ↦ ?_⟩⟩, fun k₁ k₂ hne ↦ ⟨fun e ↦ ?_⟩⟩
  · have := e.symm.degree_eq (Sum.inr (Sum.inr 0))
    have hp := hdeg_pos (e.symm (Sum.inr (Sum.inr 0))); omega
  · let z : Σ _ : Fin (k + 1), (Fin 4 ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin 1) := ⟨0, Sum.inr (Sum.inr 0)⟩
    have hz : (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1)))
        (fun _ ↦ witnessG'₀) (fun _ ↦ witnessS'₀)).degree z = 0 := by
      rw [hGenJoin_degree_eq]
      have hznot : Sum.inr (Sum.inr (0 : Fin 1)) ∉ witnessS'₀ := by simp [witnessS'₀]
      simp only [hznot, ↓reduceIte, add_zero]; convert hdeg_zero
    have hge : 0 < (hGenJoin (SimpleGraph.completeGraph (Fin (k + 1)))
        (fun _ ↦ witnessG₀) (fun _ ↦ witnessS₀)).degree (e.symm z) := by
      rw [hGenJoin_degree_eq]
      exact Nat.add_pos_left (by convert hdeg_pos (e.symm z).2) _
    have := e.symm.degree_eq z; omega
  · have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hc
    have hpos : 0 < Fintype.card ((Fin 1 ⊕ Fin 4) ⊕ (Fin 1 ⊕ Fin 4)) := by simp
    exact hne (Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hpos hc))

end CospectralGenJoin

end Papers.arxiv_2402_10557
