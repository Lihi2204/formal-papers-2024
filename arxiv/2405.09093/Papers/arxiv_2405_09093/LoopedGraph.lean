module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Data.Set.Card

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Self-Loop Graphs (`LoopedGraph`)

Local foundational support for undirected graphs with optional self-loops (`LoopedGraph V`),
their underlying simple graph `toSimpleGraph`, loop vertex set `loopSet`, simple-graph embedding
`SimpleGraph.withLoops` / `SimpleGraph.toLoopedGraph`, adjacency matrices, sorted real adjacency
eigenvalues, and self-loop graph energy.
-/

@[expose] public section

open scoped Matrix

/-- An undirected graph on vertex type `V` that may have self-loops. -/
@[ext]
structure LoopedGraph (V : Type*) where
  /-- The symmetric adjacency relation (which may hold on the diagonal `Adj v v`). -/
  Adj : V → V → Prop
  /-- Symmetry of the adjacency relation. -/
  symm : Std.Symm Adj := by infer_instance

namespace LoopedGraph

variable {V W : Type*}

/-- Symmetry of adjacency in a looped graph. -/
theorem adj_symm (L : LoopedGraph V) {u v : V} (h : L.Adj u v) : L.Adj v u :=
  L.symm.symm u v h

/-- Underlying loopless simple graph obtained by removing all self-loops of `L`. -/
def toSimpleGraph (L : LoopedGraph V) : SimpleGraph V where
  Adj u v := L.Adj u v ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨L.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

@[simp, grind =]
theorem toSimpleGraph_adj (L : LoopedGraph V) (u v : V) :
    L.toSimpleGraph.Adj u v ↔ L.Adj u v ∧ u ≠ v := Iff.rfl

/-- The set of vertices carrying a self-loop in `L`. -/
def loopSet (L : LoopedGraph V) : Set V := {v : V | L.Adj v v}

@[simp, grind =]
theorem mem_loopSet (L : LoopedGraph V) (v : V) : v ∈ L.loopSet ↔ L.Adj v v := Iff.rfl

/-- Isomorphism of looped graphs as a relation isomorphism on adjacency. -/
abbrev Iso (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) := L₁.Adj ≃r L₂.Adj

/-- The adjacency matrix of a looped graph `L` over any `[Zero R] [One R]`. -/
noncomputable def adjMatrix (L : LoopedGraph V) (R : Type*) [Zero R] [One R] : Matrix V V R :=
  letI := Classical.propDecidable
  Matrix.of fun u v ↦ if L.Adj u v then 1 else 0

theorem adjMatrix_apply (L : LoopedGraph V) (R : Type*) [Zero R] [One R] (u v : V) :
    L.adjMatrix R u v = @ite R (L.Adj u v) (Classical.propDecidable _) 1 0 := rfl

@[simp]
theorem adjMatrix_apply_of_adj {L : LoopedGraph V} {R : Type*} [Zero R] [One R] {u v : V}
    (h : L.Adj u v) : L.adjMatrix R u v = 1 := by
  classical
  simp [adjMatrix, h]

@[simp]
theorem adjMatrix_apply_of_not_adj {L : LoopedGraph V} {R : Type*} [Zero R] [One R] {u v : V}
    (h : ¬ L.Adj u v) : L.adjMatrix R u v = 0 := by
  classical
  simp [adjMatrix, h]

theorem transpose_adjMatrix (L : LoopedGraph V) (R : Type*) [Zero R] [One R] :
    (L.adjMatrix R)ᵀ = L.adjMatrix R := by
  ext u v
  simp only [Matrix.transpose_apply]
  by_cases h : L.Adj v u
  · rw [adjMatrix_apply_of_adj h, adjMatrix_apply_of_adj (L.adj_symm h)]
  · rw [adjMatrix_apply_of_not_adj h, adjMatrix_apply_of_not_adj (fun h' ↦ h (L.adj_symm h'))]

theorem isSymm_adjMatrix (L : LoopedGraph V) (R : Type*) [Zero R] [One R] :
    (L.adjMatrix R).IsSymm :=
  L.transpose_adjMatrix R

theorem isHermitian_adjMatrix_real (L : LoopedGraph V) : (L.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact L.transpose_adjMatrix ℝ

/-- Sorted (antitone) real adjacency eigenvalues of a finite looped graph `L`. -/
noncomputable def adjEigenvalues [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    Fin (Fintype.card V) → ℝ :=
  L.isHermitian_adjMatrix_real.eigenvalues₀

theorem adjEigenvalues_def [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    L.adjEigenvalues = L.isHermitian_adjMatrix_real.eigenvalues₀ := rfl

theorem adjEigenvalues_antitone [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    Antitone L.adjEigenvalues :=
  L.isHermitian_adjMatrix_real.eigenvalues₀_antitone

theorem roots_charpoly_adjMatrix_real [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    ((L.adjMatrix ℝ).charpoly).roots = Multiset.map L.adjEigenvalues Finset.univ.val := by
  simpa [adjEigenvalues_def] using L.isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues₀

theorem charpoly_adjMatrix_real_eq_prod [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    (L.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (L.adjEigenvalues i)) := by
  rw [L.isHermitian_adjMatrix_real.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

theorem sum_adjEigenvalues_eq_ncard_loopSet [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    ∑ i : Fin (Fintype.card V), L.adjEigenvalues i = (L.loopSet.ncard : ℝ) := by
  classical
  have hsum : ∑ i : Fin (Fintype.card V), L.adjEigenvalues i =
      ∑ v : V, L.isHermitian_adjMatrix_real.eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  have htr : (L.adjMatrix ℝ).trace = ∑ v : V, L.isHermitian_adjMatrix_real.eigenvalues v := by
    simpa using L.isHermitian_adjMatrix_real.trace_eq_sum_eigenvalues
  rw [hsum, ← htr, Matrix.trace]
  have hdiag : ∀ v : V, Matrix.diag (L.adjMatrix ℝ) v = if v ∈ L.loopSet then (1 : ℝ) else 0 := by
    intro v
    by_cases hv : L.Adj v v <;> simp [Matrix.diag_apply, hv]
  simp_rw [hdiag, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

/-- The self-loop graph energy `∑ i, |λ_i(L) - |L.loopSet| / |V||`. -/
noncomputable def energy [Fintype V] [DecidableEq V] (L : LoopedGraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V),
    |L.adjEigenvalues i - (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)|

theorem energy_def [Fintype V] [DecidableEq V] (L : LoopedGraph V) :
    L.energy = ∑ i : Fin (Fintype.card V),
      |L.adjEigenvalues i - (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)| := rfl

theorem energy_nonneg [Fintype V] [DecidableEq V] (L : LoopedGraph V) : 0 ≤ L.energy :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem energy_isEmpty [Fintype V] [DecidableEq V] [IsEmpty V] (L : LoopedGraph V) :
    L.energy = 0 := by
  simp [energy_def]

theorem Iso.adjMatrix_eq {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂)
    (R : Type*) [Zero R] [One R] :
    L₁.adjMatrix R = Matrix.reindex e.toEquiv.symm e.toEquiv.symm (L₂.adjMatrix R) := by
  ext u v
  change L₁.adjMatrix R u v = L₂.adjMatrix R (e u) (e v)
  by_cases h : L₁.Adj u v
  · rw [adjMatrix_apply_of_adj h, adjMatrix_apply_of_adj (e.map_rel_iff.mpr h)]
  · rw [adjMatrix_apply_of_not_adj h,
      adjMatrix_apply_of_not_adj (fun h' ↦ h (e.map_rel_iff.mp h'))]

theorem Iso.charpoly_adjMatrix_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) (R : Type*) [CommRing R] :
    (L₁.adjMatrix R).charpoly = (L₂.adjMatrix R).charpoly := by
  rw [e.adjMatrix_eq R, Matrix.charpoly_reindex]

theorem Iso.adjEigenvalues_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.adjEigenvalues = L₂.adjEigenvalues ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn L₁.adjEigenvalues = List.ofFn L₂.adjEigenvalues := by
    rw [adjEigenvalues_def, adjEigenvalues_def,
      ← L₁.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← L₂.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_adjMatrix_eq ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hi₁ : i.val < Fintype.card V := i.isLt
  have hi₂ : i.val < Fintype.card W := by rwa [← Fintype.card_congr e.toEquiv]
  simp only [List.getElem?_ofFn, hi₁, hi₂, dite_true, Option.some.injEq] at hget
  exact hget

theorem Iso.ncard_loopSet_eq {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.loopSet.ncard = L₂.loopSet.ncard := by
  have himg : (e : V → W) '' L₁.loopSet = L₂.loopSet := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact e.map_rel_iff.mpr hv
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have h : L₂.Adj (e (e.symm w)) (e (e.symm w)) := by simpa using hw
      exact e.map_rel_iff.mp h
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

theorem Iso.energy_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.energy = L₂.energy := by
  rw [energy_def, energy_def, e.adjEigenvalues_eq, e.ncard_loopSet_eq]
  refine Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun i ↦ ?_
  simp [Fintype.card_congr e.toEquiv]

end LoopedGraph

namespace SimpleGraph

variable {V : Type*}

/-- Attach self-loops to a simple graph `G` on the vertex subset `S`. -/
def withLoops (G : SimpleGraph V) (S : Set V) : LoopedGraph V where
  Adj u v := G.Adj u v ∨ (u = v ∧ u ∈ S)
  symm := ⟨fun _ _ h ↦ h.elim (fun hG ↦ Or.inl hG.symm) fun ⟨heq, hS⟩ ↦
    Or.inr ⟨heq.symm, heq ▸ hS⟩⟩

@[grind =]
theorem withLoops_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (G.withLoops S).Adj u v ↔ G.Adj u v ∨ (u = v ∧ u ∈ S) := Iff.rfl

@[simp, grind =]
theorem withLoops_adj_self (G : SimpleGraph V) (S : Set V) (v : V) :
    (G.withLoops S).Adj v v ↔ v ∈ S := by
  simp [withLoops_adj]

theorem withLoops_adj_of_ne (G : SimpleGraph V) (S : Set V) {u v : V} (h : u ≠ v) :
    (G.withLoops S).Adj u v ↔ G.Adj u v := by
  simp [withLoops_adj, h]

@[simp, grind =]
theorem toSimpleGraph_withLoops (G : SimpleGraph V) (S : Set V) :
    (G.withLoops S).toSimpleGraph = G := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [withLoops_adj, huv]

@[simp, grind =]
theorem loopSet_withLoops (G : SimpleGraph V) (S : Set V) :
    (G.withLoops S).loopSet = S := by
  ext v; simp

/-- View a simple graph `G` as a looped graph with no self-loops. -/
def toLoopedGraph (G : SimpleGraph V) : LoopedGraph V := G.withLoops ∅

theorem toLoopedGraph_def (G : SimpleGraph V) : G.toLoopedGraph = G.withLoops ∅ := rfl

@[simp, grind =]
theorem toLoopedGraph_adj (G : SimpleGraph V) (u v : V) :
    G.toLoopedGraph.Adj u v ↔ G.Adj u v := by
  simp [toLoopedGraph_def, withLoops_adj]

@[simp, grind =]
theorem toSimpleGraph_toLoopedGraph (G : SimpleGraph V) :
    G.toLoopedGraph.toSimpleGraph = G :=
  G.toSimpleGraph_withLoops ∅

@[simp, grind =]
theorem loopSet_toLoopedGraph (G : SimpleGraph V) :
    G.toLoopedGraph.loopSet = ∅ :=
  G.loopSet_withLoops ∅

theorem adjMatrix_withLoops [DecidableEq V] (G : SimpleGraph V) (S : Set V) (R : Type*)
    [AddZeroClass R] [One R] [DecidableRel G.Adj] :
    (G.withLoops S).adjMatrix R =
      Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) + G.adjMatrix R := by
  ext u v
  by_cases huv : u = v
  · subst huv
    by_cases hu : u ∈ S <;> simp [hu]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add]
    by_cases hG : G.Adj u v
    · rw [LoopedGraph.adjMatrix_apply_of_adj ((G.withLoops_adj_of_ne S huv).mpr hG),
        G.adjMatrix_apply, ite_eq_left hG]
    · rw [LoopedGraph.adjMatrix_apply_of_not_adj
        (fun h ↦ hG ((G.withLoops_adj_of_ne S huv).mp h)),
        G.adjMatrix_apply, ite_eq_right hG]

theorem adjMatrix_toLoopedGraph (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] : G.toLoopedGraph.adjMatrix R = G.adjMatrix R := by
  ext u v
  by_cases hG : G.Adj u v
  · rw [LoopedGraph.adjMatrix_apply_of_adj ((G.toLoopedGraph_adj u v).mpr hG),
      G.adjMatrix_apply, ite_eq_left hG]
  · rw [LoopedGraph.adjMatrix_apply_of_not_adj (fun h ↦ hG ((G.toLoopedGraph_adj u v).mp h)),
      G.adjMatrix_apply, ite_eq_right hG]

/-- The self-loop graph energy of `G` with loops at `S`. -/
noncomputable def selfLoopEnergy [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Set V) : ℝ :=
  (G.withLoops S).energy

theorem selfLoopEnergy_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Set V) :
    G.selfLoopEnergy S = (G.withLoops S).energy := rfl

theorem energy_toLoopedGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.toLoopedGraph.energy = G.energy := by
  have heig : G.toLoopedGraph.adjEigenvalues = G.adjEigenvalues := by
    rw [LoopedGraph.adjEigenvalues_def, SimpleGraph.adjEigenvalues_def]
    have hmat := G.adjMatrix_toLoopedGraph ℝ
    have hlist :
        List.ofFn G.toLoopedGraph.isHermitian_adjMatrix_real.eigenvalues₀ =
          List.ofFn G.isHermitian_adjMatrix_real.eigenvalues₀ := by
      rw [← G.toLoopedGraph.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
        ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hmat]
    funext i
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
    simpa [List.getElem?_ofFn, i.isLt] using hget
  rw [LoopedGraph.energy_def, SimpleGraph.energy_def, G.loopSet_toLoopedGraph, heig]
  simp

private lemma eigenvalues₀_one_real [Fintype V] [DecidableEq V] (j : Fin (Fintype.card V)) :
    (Matrix.isHermitian_one (n := V) (α := ℝ)).eigenvalues₀ j = 1 := by
  let v₀ : V := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) j
  have h1 : (Matrix.isHermitian_one (n := V) (α := ℝ)).eigenvalues₀ j =
      (Matrix.isHermitian_one (n := V) (α := ℝ)).eigenvalues v₀ := by
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  set v := (Matrix.isHermitian_one (n := V) (α := ℝ)).eigenvectorBasis v₀
  have hv_ne : (v : V → ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖v‖ = 1 :=
      (Matrix.isHermitian_one (n := V) (α := ℝ)).eigenvectorBasis.orthonormal.1 _
    have hv0 : v = 0 := by
      ext i
      exact congrFun h0 i
    simp [hv0] at hnorm
  have heig := (Matrix.isHermitian_one (n := V) (α := ℝ)).mulVec_eigenvectorBasis v₀
  rw [Matrix.one_mulVec] at heig
  rw [h1]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
  have hk_eq := congrFun heig k
  simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
  exact mul_right_cancel₀ hk (by simpa [one_mul] using hk_eq.symm)

theorem selfLoopEnergy_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.selfLoopEnergy Set.univ = G.energy := by
  rw [selfLoopEnergy_def, LoopedGraph.energy_def, SimpleGraph.energy_def, G.loopSet_withLoops,
    Set.ncard_univ, Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmat : (G.withLoops Set.univ).adjMatrix ℝ = G.adjMatrix ℝ + (1 : Matrix V V ℝ) := by
      rw [G.adjMatrix_withLoops Set.univ ℝ, add_comm]
      congr 1
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
    have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
    have hI : (1 : Matrix V V ℝ).IsHermitian := Matrix.isHermitian_one
    have hcongr : (G.withLoops Set.univ).adjEigenvalues = (hA.add hI).eigenvalues₀ := by
      rw [LoopedGraph.adjEigenvalues_def]
      have hlist :
          List.ofFn (G.withLoops Set.univ).isHermitian_adjMatrix_real.eigenvalues₀ =
            List.ofFn (hA.add hI).eigenvalues₀ := by
        rw [← (G.withLoops Set.univ).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
          ← (hA.add hI).sort_roots_charpoly_eq_eigenvalues₀, hmat]
      funext i
      have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
      simpa [List.getElem?_ofFn, i.isLt] using hget
    have heig : ∀ i : Fin (Fintype.card V),
        (G.withLoops Set.univ).adjEigenvalues i = G.adjEigenvalues i + 1 := by
      intro i
      rw [hcongr, SimpleGraph.adjEigenvalues_def]
      refine le_antisymm ?_ ?_
      · have hup := hA.eigenvalues₀_add_le hI (i := i) (j := ⟨0, Fintype.card_pos⟩) (k := i)
          (by simp)
        rwa [eigenvalues₀_one_real] at hup
      · have hlo := hA.le_eigenvalues₀_add hI (i := i)
          (j := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) (k := i)
          (by dsimp; omega)
        rwa [eigenvalues₀_one_real] at hlo
    simp_rw [heig, div_self hn, add_sub_cancel_right]

end SimpleGraph

namespace LoopedGraph

variable {V : Type*}

@[simp, grind =]
theorem toSimpleGraph_withLoops_loopSet (L : LoopedGraph V) :
    L.toSimpleGraph.withLoops L.loopSet = L := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [SimpleGraph.withLoops_adj, huv]

end LoopedGraph
