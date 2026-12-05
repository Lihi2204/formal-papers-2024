module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17505.Circuits
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Non-Backtracking Operators, Generating Function, and Serre–Chebyshev Identity

This module formalizes Sections 2.1 and 2.3 (Definition 2.3, Lemma 2.3, and Lemma 2.7) of Gong, Li,
and Liu (*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs*, `arXiv:2406.17505v3`) on `TauCeti.SerreGraph` under standard Lean axioms:

- Non-backtracking walk kernels `nbwMatrix` and `adjMatrix`, bounded linear operators `nbwOp` and
  `adjOp` on $\ell^2(V, \mathbb{C})$, Schur norm bounds, self-adjointness of `adjOp`, and the
  three-term recurrences.
- Operator generating function (`Lemma \ref{green}`, eq. `\eqref{recurrencerelationnbmatrices}`) on
  the convergence disk $\|t\| < q^{-1}$, together with a counterexample at $q = 4, t = 1/2$
  (and $t = 3/8$) showing why the printed bound $|t| < q^{-1/2}$ lies outside the convergence disk.
- Serre–Chebyshev operator identity $A_r = q^{r/2} X_{r,q}(q^{-1/2} A)$ (`Lemma \ref{ArandXrq}`,
  eq. `\eqref{Serrechebyshevmoment}`).
-/


public section

namespace Papers.arxiv_2406_17505

open Filter Polynomial TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal


/-! ### 1. Non-Backtracking Kernels and Bounded Operators on $\ell^2(V)$ (Section 2.1b) -/

section NonBacktrackingOperators

/-- The non-backtracking walk kernel $A_r(u, v) = N_r(u, v) \in \mathbb{C}$ of length `r`. -/
@[expose] noncomputable def nbwMatrix (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) : ℂ :=
  (nbwCount Γ r u v : ℂ)

/-- The adjacency kernel $A(u, v) = N_1(u, v) \in \mathbb{C}$ of a Serre graph. -/
@[expose] noncomputable def adjMatrix (Γ : SerreGraph) (u v : Γ.V) : ℂ :=
  nbwMatrix Γ 1 u v

/-- Definitional unfolding of `nbwMatrix`. -/
theorem nbwMatrix_def (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    nbwMatrix Γ r u v = (nbwCount Γ r u v : ℂ) := rfl

/-- Definitional unfolding of `adjMatrix`. -/
theorem adjMatrix_def (Γ : SerreGraph) (u v : Γ.V) :
    adjMatrix Γ u v = nbwMatrix Γ 1 u v := rfl

/-- Symmetry of the non-backtracking walk kernel: $A_r(u, v) = A_r(v, u)$. -/
theorem nbwMatrix_symm (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    nbwMatrix Γ r u v = nbwMatrix Γ r v u := by
  simp [nbwMatrix, nbwCount_symm]

/-- Symmetry of the adjacency kernel: $A(u, v) = A(v, u)$. -/
theorem adjMatrix_symm (Γ : SerreGraph) (u v : Γ.V) :
    adjMatrix Γ u v = adjMatrix Γ v u :=
  nbwMatrix_symm Γ 1 u v

/-- Diagonal entry of the zeroth non-backtracking kernel: $A_0(u, u) = 1$. -/
@[simp] theorem nbwMatrix_zero_self (Γ : SerreGraph) (u : Γ.V) :
    nbwMatrix Γ 0 u u = 1 := by
  simp [nbwMatrix]

/-- Off-diagonal entry of the zeroth non-backtracking kernel: $A_0(u, v) = 0$ for $u \neq v$. -/
@[simp] theorem nbwMatrix_zero_of_ne {Γ : SerreGraph} {u v : Γ.V} (huv : u ≠ v) :
    nbwMatrix Γ 0 u v = 0 := by
  simp [nbwMatrix, huv]

/-- Indicator formula for the zeroth non-backtracking kernel $A_0(u, v) = \mathbf{1}_{u = v}$. -/
theorem nbwMatrix_zero (Γ : SerreGraph) [DecidableEq Γ.V] (u v : Γ.V) :
    nbwMatrix Γ 0 u v = if u = v then 1 else 0 := by
  split_ifs with huv
  · subst huv; exact nbwMatrix_zero_self Γ u
  · exact nbwMatrix_zero_of_ne huv

private noncomputable def nbwSupport (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (r : ℕ) (u : Γ.V) : Finset Γ.V :=
  have : Finite (Σ v : Γ.V, Nbw Γ r u v) := finite_nbwFrom hReg.isLocallyFinite r u
  (Set.finite_range (Sigma.fst : (Σ v : Γ.V, Nbw Γ r u v) → Γ.V)).toFinset

private theorem mem_nbwSupport_iff {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    {r : ℕ} {u v : Γ.V} :
    v ∈ nbwSupport Γ hReg r u ↔ Nonempty (Nbw Γ r u v) := by
  unfold nbwSupport
  rw [Set.Finite.mem_toFinset, Set.mem_range]
  exact ⟨fun ⟨⟨w, γ⟩, hw⟩ => ⟨hw ▸ γ⟩, fun ⟨γ⟩ => ⟨⟨v, γ⟩, rfl⟩⟩

private theorem nbwCount_eq_zero_of_notMem_nbwSupport {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) {r : ℕ} {u v : Γ.V} (hv : v ∉ nbwSupport Γ hReg r u) :
    nbwCount Γ r u v = 0 := by
  rw [mem_nbwSupport_iff, not_nonempty_iff] at hv
  rw [nbwCount_def, Nat.card_eq_zero.mpr (Or.inl hv)]

private theorem nbwMatrix_eq_zero_of_notMem_nbwSupport {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) {r : ℕ} {u v : Γ.V} (hv : v ∉ nbwSupport Γ hReg r u) :
    nbwMatrix Γ r u v = 0 := by
  simp [nbwMatrix, nbwCount_eq_zero_of_notMem_nbwSupport hReg hv]

private theorem sum_nbwCount_nbwSupport {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (u : Γ.V) :
    ∑ v ∈ nbwSupport Γ hReg r u, nbwCount Γ r u v =
      if r = 0 then 1 else (q + 1) * q ^ (r - 1) := by
  classical
  have : Finite (NbwFrom Γ r u) := finite_nbwFrom hReg.isLocallyFinite r u
  have : ∀ v : Γ.V, Finite (Nbw Γ r u v) := fun v => finite_nbw hReg.isLocallyFinite r u v
  have heq : NbwFrom Γ r u ≃ Σ v : nbwSupport Γ hReg r u, Nbw Γ r u v.1 :=
    { toFun := fun γ => ⟨⟨γ.1, (mem_nbwSupport_iff hReg).mpr ⟨γ.2⟩⟩, γ.2⟩
      invFun := fun s => ⟨s.1.1, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← natCard_nbwFrom_eq hReg r u, Nat.card_congr heq, Nat.card_sigma,
    ← Finset.sum_coe_sort (nbwSupport Γ hReg r u) (fun v => nbwCount Γ r u v)]
  rfl

private theorem nbwCount_tsum_eq_sum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (u : Γ.V) (g : Γ.V → ℝ) :
    (∑' v : Γ.V, (nbwCount Γ r u v : ℝ) * g v) =
      ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) * g v :=
  tsum_eq_sum fun v hv => by simp [nbwCount_eq_zero_of_notMem_nbwSupport hReg hv]

private theorem nbwMatrix_tsum_eq_sum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (u : Γ.V) (g : Γ.V → ℂ) :
    (∑' v : Γ.V, nbwMatrix Γ r u v * g v) =
      ∑ v ∈ nbwSupport Γ hReg r u, nbwMatrix Γ r u v * g v :=
  tsum_eq_sum fun v hv => by simp [nbwMatrix_eq_zero_of_notMem_nbwSupport hReg hv]

private theorem adjMatrix_tsum_eq_sum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u : Γ.V) (g : Γ.V → ℂ) :
    (∑' v : Γ.V, adjMatrix Γ u v * g v) =
      ∑ v ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u v * g v :=
  nbwMatrix_tsum_eq_sum hReg 1 u g

private def revNbw {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) : Nbw Γ r v u :=
  ⟨γ.path.reverse, (Path.isReduced_reverse Γ γ.path).mpr γ.isReduced,
    (Quiver.Path.length_reverse γ.path).trans γ.length⟩

private theorem revNbw_revNbw {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) :
    revNbw (revNbw γ) = γ :=
  Nbw.ext (Quiver.Path.reverse_reverse γ.path)

private theorem nbw_reverse_darts {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) :
    (revNbw γ).darts = (Path.darts Γ γ.path).reverse.map Γ.rev := by
  rw [Nbw.darts_def]
  exact Path.darts_reverse Γ γ.path

private def nbwOneEquivDart (Γ : SerreGraph) (u v : Γ.V) :
    Nbw Γ 1 u v ≃ {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} where
  toFun γ :=
    ⟨γ.darts.head (List.ne_nil_of_length_eq_add_one γ.length_darts), by
      have hne := List.ne_nil_of_length_eq_add_one γ.length_darts
      obtain ⟨e, he⟩ := List.length_eq_one_iff.mp γ.length_darts
      have hhead : γ.darts.head hne = e := by simp [he]
      have hlast : γ.darts.getLast hne = e := by simp [he]
      rw [hhead]
      refine ⟨hhead ▸ Path.src_eq_of_mem_head?_darts Γ γ.path (List.head_mem_head? hne), ?_⟩
      rw [← hlast]
      exact Path.tgt_eq_of_mem_getLast?_darts Γ γ.path (List.getLast_mem_getLast? hne)⟩
  invFun e :=
    ⟨Quiver.Hom.toPath (⟨e.1, e.2.1, e.2.2⟩ : Quiver.Hom u v), Path.isReduced_toPath Γ _, rfl⟩
  left_inv γ := by
    apply Nbw.ext_darts
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp γ.length_darts
    have hhead : γ.darts.head (List.ne_nil_of_length_eq_add_one γ.length_darts) = e := by simp [he]
    dsimp only
    rw [Nbw.darts_def, Path.darts_toPath]
    exact (congrArg (fun x => [x]) hhead).trans he.symm
  right_inv e := Subtype.ext (by
    have hdarts : (⟨Quiver.Hom.toPath (⟨e.1, e.2.1, e.2.2⟩ : Quiver.Hom u v),
        Path.isReduced_toPath Γ _, rfl⟩ : Nbw Γ 1 u v).darts = [e.1] := by
      rw [Nbw.darts_def]; exact Path.darts_toPath Γ _
    simp [hdarts])

private def stepOutDartEquiv {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (r : ℕ) (u v : Γ.V) :
    (Σ w : nbwSupport Γ hReg 1 u, Nbw Γ 1 u w.1 × Nbw Γ r w.1 v) ≃
      Σ e : outDarts Γ u, Nbw Γ r (Γ.tgt e.1) v where
  toFun s := by
    obtain ⟨d, hd1, hd2⟩ := nbwOneEquivDart Γ u s.1.1 s.2.1
    exact ⟨⟨d, hd1⟩, hd2 ▸ s.2.2⟩
  invFun p :=
    let γ₁ := (nbwOneEquivDart Γ u (Γ.tgt p.1.1)).symm ⟨p.1.1, p.1.2, rfl⟩
    ⟨⟨Γ.tgt p.1.1, (mem_nbwSupport_iff hReg).mpr ⟨γ₁⟩⟩, γ₁, p.2⟩
  left_inv s := by
    rcases s with ⟨⟨w, hw_mem⟩, γ₁, γ₂⟩
    dsimp only
    have hinv : (nbwOneEquivDart Γ u w).symm (nbwOneEquivDart Γ u w γ₁) = γ₁ :=
      (nbwOneEquivDart Γ u w).symm_apply_apply γ₁
    generalize hd : nbwOneEquivDart Γ u w γ₁ = d at hinv ⊢
    rcases d with ⟨d, hd1, hd2⟩
    subst hd2
    refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext hinv rfl))
  right_inv p := by
    rcases p with ⟨⟨e, he⟩, γ₂⟩
    dsimp only
    have happ : nbwOneEquivDart Γ u (Γ.tgt e)
        ((nbwOneEquivDart Γ u (Γ.tgt e)).symm ⟨e, he, rfl⟩) = ⟨e, he, rfl⟩ :=
      (nbwOneEquivDart Γ u (Γ.tgt e)).apply_symm_apply ⟨e, he, rfl⟩
    generalize hd : nbwOneEquivDart Γ u (Γ.tgt e)
      ((nbwOneEquivDart Γ u (Γ.tgt e)).symm ⟨e, he, rfl⟩) = d at happ ⊢
    cases happ
    rfl

private def stepDartIsChain (Γ : SerreGraph) : List Γ.E → Prop
  | [] => True
  | _ :: [] => True
  | a :: b :: L => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a ∧ stepDartIsChain Γ (b :: L)

private theorem stepDartIsChain_iff_isChain (Γ : SerreGraph) (L : List Γ.E) :
    stepDartIsChain Γ L ↔ L.IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a) := by
  induction L with
  | nil => simp [stepDartIsChain]
  | cons a L ih =>
    cases L with
    | nil => simp [stepDartIsChain]
    | cons b L =>
      simp only [stepDartIsChain, List.isChain_cons_cons, ih, and_assoc]

private theorem stepDartIsChain_append_singleton (Γ : SerreGraph) (L : List Γ.E) (e : Γ.E) :
    stepDartIsChain Γ (L ++ [e]) ↔
      stepDartIsChain Γ L ∧ ∀ d ∈ L.getLast?, Γ.tgt d = Γ.src e ∧ e ≠ Γ.rev d := by
  induction L with
  | nil => simp [stepDartIsChain]
  | cons a L ih =>
    cases L with
    | nil => simp [stepDartIsChain]
    | cons b L' =>
      rw [List.cons_append, List.cons_append, stepDartIsChain, List.getLast?_cons_cons,
        ← List.cons_append, ih, stepDartIsChain]
      tauto

private theorem path_stepDartIsChain (Γ : SerreGraph) {u v : Γ.V} (p : Γ.Path u v)
    (hp : Path.IsReduced Γ p) : stepDartIsChain Γ (Path.darts Γ p) := by
  induction p with
  | nil => rw [Path.darts_nil]; trivial
  | @cons w z p e ih =>
    rw [Path.darts_cons, stepDartIsChain_append_singleton]
    refine ⟨ih (hp.of_cons Γ), fun d hd => ?_⟩
    refine ⟨(Path.tgt_eq_of_mem_getLast?_darts Γ p hd).trans e.2.1.symm, ?_⟩
    rw [Path.isReduced_iff_isChain, Path.darts_cons, List.isChain_append] at hp
    exact hp.2.2 d hd e.1 (by simp)

private def stepPathOfDarts (Γ : SerreGraph) (u : Γ.V) :
    (L : List Γ.E) → (∀ d ∈ L.head?, Γ.src d = u) → stepDartIsChain Γ L →
      Σ w : Γ.V, Γ.Path u w
  | [], _, _ => ⟨u, Quiver.Path.nil⟩
  | e :: L, hsrc, hch =>
    have he_src : Γ.src e = u := hsrc e rfl
    have he : Quiver.Hom u (Γ.tgt e) := ⟨e, he_src, rfl⟩
    have hsrc' : ∀ d ∈ L.head?, Γ.src d = Γ.tgt e := by
      cases L with
      | nil => simp
      | cons f L' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
        exact hch.1.symm
    have hch' : stepDartIsChain Γ L := by
      cases L with
      | nil => trivial
      | cons _ _ => exact hch.2.2
    let ⟨w, p⟩ := stepPathOfDarts Γ (Γ.tgt e) L hsrc' hch'
    ⟨w, (Quiver.Hom.toPath he).comp p⟩

private theorem stepPathOfDarts_darts (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (hsrc : ∀ d ∈ L.head?, Γ.src d = u) (hch : stepDartIsChain Γ L) :
    Path.darts Γ (stepPathOfDarts Γ u L hsrc hch).2 = L := by
  induction L generalizing u with
  | nil => exact Path.darts_nil Γ u
  | cons e L ih =>
    simp only [stepPathOfDarts, Path.darts_comp, Path.darts_toPath, List.singleton_append, ih]

private theorem stepPathOfDarts_isReduced (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (hsrc : ∀ d ∈ L.head?, Γ.src d = u) (hch : stepDartIsChain Γ L) :
    Path.IsReduced Γ (stepPathOfDarts Γ u L hsrc hch).2 := by
  rw [Path.isReduced_iff_isChain, stepPathOfDarts_darts]
  exact ((stepDartIsChain_iff_isChain Γ L).mp hch).imp fun _ _ h => h.2

private def stepPathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Γ.Path u w₂ :=
  hw ▸ p

private theorem stepPathCastEnd_darts {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.darts Γ (stepPathCastEnd hw p) = Path.darts Γ p := by
  subst hw; rfl

private theorem stepPathCastEnd_isReduced {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.IsReduced Γ (stepPathCastEnd hw p) ↔ Path.IsReduced Γ p := by
  subst hw; rfl

private theorem stepPathCastEnd_length {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : (stepPathCastEnd hw p).length = p.length := by
  subst hw; rfl

private structure IsNbwDartList (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) (L : List Γ.E) : Prop where
  length_eq : L.length = r
  head_src : ∀ d ∈ L.head?, Γ.src d = u
  last_tgt : ∀ d ∈ L.getLast?, Γ.tgt d = v
  nil_endpoints : L = [] → u = v
  isChain : stepDartIsChain Γ L

private theorem stepPathOfDarts_fst_eq {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} {L : List Γ.E}
    (hL : IsNbwDartList Γ r u v L) :
    (stepPathOfDarts Γ u L hL.head_src hL.isChain).1 = v := by
  cases L with
  | nil => exact hL.nil_endpoints rfl
  | cons e L' =>
    have hlast_ne : (e :: L').getLast (List.cons_ne_nil e L') ∈ (e :: L').getLast? :=
      List.getLast_mem_getLast? (List.cons_ne_nil e L')
    have hlast_sp :
        (Path.darts Γ (stepPathOfDarts Γ u (e :: L') hL.head_src hL.isChain).2).getLast? =
        some ((e :: L').getLast (List.cons_ne_nil e L')) := by
      rw [stepPathOfDarts_darts]; exact List.getLast_mem_getLast? _
    exact (Path.tgt_eq_of_mem_getLast?_darts Γ _ hlast_sp).symm.trans (hL.last_tgt _ hlast_ne)

private noncomputable def nbwOfDartList (Γ : SerreGraph) {r : ℕ} {u v : Γ.V}
    (L : {L : List Γ.E // IsNbwDartList Γ r u v L}) : Nbw Γ r u v :=
  ⟨stepPathCastEnd (stepPathOfDarts_fst_eq L.2)
      (stepPathOfDarts Γ u L.1 L.2.head_src L.2.isChain).2,
    (stepPathCastEnd_isReduced _ _).mpr
      (stepPathOfDarts_isReduced Γ u L.1 L.2.head_src L.2.isChain),
    (stepPathCastEnd_length _ _).trans
      (by rw [← Path.length_darts, stepPathOfDarts_darts, L.2.length_eq])⟩

private theorem nbwOfDartList_darts (Γ : SerreGraph) {r : ℕ} {u v : Γ.V}
    (L : {L : List Γ.E // IsNbwDartList Γ r u v L}) :
    (nbwOfDartList Γ L).darts = L.1 := by
  rw [Nbw.darts_def, nbwOfDartList, stepPathCastEnd_darts, stepPathOfDarts_darts]

private noncomputable def nbwEquivDartList (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    Nbw Γ r u v ≃ {L : List Γ.E // IsNbwDartList Γ r u v L} where
  toFun γ := ⟨γ.darts,
    { length_eq := γ.length_darts
      head_src := fun _ hd => Path.src_eq_of_mem_head?_darts Γ γ.path hd
      last_tgt := fun _ hd => Path.tgt_eq_of_mem_getLast?_darts Γ γ.path hd
      nil_endpoints := fun hnil => by
        rcases hp : γ.path with _ | _
        · rfl
        · rw [Nbw.darts_def, hp, Path.darts_cons] at hnil; simp at hnil
      isChain := path_stepDartIsChain Γ γ.path γ.isReduced }⟩
  invFun := nbwOfDartList Γ
  left_inv γ := Nbw.ext_darts (nbwOfDartList_darts Γ _)
  right_inv L := Subtype.ext (nbwOfDartList_darts Γ L)

private theorem nbwCount_two_tsum {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u v : Γ.V) :
    (∑' w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ 1 w v) =
      nbwCount Γ 2 u v + (q + 1) * (if u = v then 1 else 0) := by
  classical
  have : Finite (nbwSupport Γ hReg 1 u) := Finset.finite_toSet _
  have : Finite (outDarts Γ u) := (hReg u).1.to_subtype
  have : ∀ w, Finite (Nbw Γ 1 u w) := fun w => finite_nbw hReg.isLocallyFinite 1 u w
  have : ∀ w, Finite (Nbw Γ 1 w v) := fun w => finite_nbw hReg.isLocallyFinite 1 w v
  have : ∀ e : outDarts Γ u, Finite (Nbw Γ 1 (Γ.tgt e.1) v) := fun _ => inferInstance
  have htsum : (∑' w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ 1 w v) =
      ∑ w ∈ nbwSupport Γ hReg 1 u, nbwCount Γ 1 u w * nbwCount Γ 1 w v :=
    tsum_eq_sum fun w hw => by simp [nbwCount_eq_zero_of_notMem_nbwSupport hReg hw]
  have hcard_sigma : (∑ w ∈ nbwSupport Γ hReg 1 u, nbwCount Γ 1 u w * nbwCount Γ 1 w v) =
      Nat.card (Σ e : outDarts Γ u, Nbw Γ 1 (Γ.tgt e.1) v) := by
    rw [← Nat.card_congr (stepOutDartEquiv hReg 1 u v), Nat.card_sigma,
      ← Finset.sum_coe_sort (nbwSupport Γ hReg 1 u) (fun w => nbwCount Γ 1 u w * nbwCount Γ 1 w v)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.card_prod, nbwCount_def, nbwCount_def]
  rw [htsum, hcard_sigma]
  let E2 := Σ e : outDarts Γ u, {f : Γ.E // Γ.src f = Γ.tgt e.1 ∧ Γ.tgt f = v}
  have heq1 : (Σ e : outDarts Γ u, Nbw Γ 1 (Γ.tgt e.1) v) ≃ E2 :=
    Equiv.sigmaCongrRight fun e => nbwOneEquivDart Γ (Γ.tgt e.1) v
  have heq2_list : E2 ≃ {L : List Γ.E // IsNbwDartList Γ 2 u v L} ⊕ {e : outDarts Γ u // u = v} :=
    { toFun := fun p =>
        if hrev : p.2.1 = Γ.rev p.1.1 then
          Sum.inr ⟨p.1, p.1.2.symm.trans ((Γ.tgt_rev p.1.1).symm.trans
            ((congrArg Γ.tgt hrev.symm).trans p.2.2.2))⟩
        else
          Sum.inl ⟨[p.1.1, p.2.1],
            { length_eq := rfl
              head_src := by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
                exact p.1.2
              last_tgt := by
                simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
                  Option.some.injEq, forall_eq']
                exact p.2.2.2
              nil_endpoints := fun h => nomatch h
              isChain := ⟨p.2.2.1.symm, hrev, trivial⟩ }⟩
      invFun :=
        let decode2 : (L : List Γ.E) → IsNbwDartList Γ 2 u v L → E2 := fun
          | [], hL => False.elim (by have h := hL.length_eq; simp at h)
          | [_], hL => False.elim (by have h := hL.length_eq; simp at h)
          | [e, f], hL =>
            ⟨⟨e, hL.head_src e rfl⟩, ⟨f, hL.isChain.1.symm, hL.last_tgt f rfl⟩⟩
          | _ :: _ :: _ :: _, hL => False.elim (by have h := hL.length_eq; simp at h)
        fun
        | Sum.inl ⟨L, hL⟩ => decode2 L hL
        | Sum.inr e => ⟨e.1, ⟨Γ.rev e.1.1, Γ.src_rev e.1.1, (Γ.tgt_rev e.1.1).trans
            (e.1.2.trans e.2)⟩⟩
      left_inv := fun p => by
        dsimp only
        split_ifs with hrev
        · rcases p with ⟨e, f, hf1, hf2⟩
          dsimp only at hrev ⊢
          subst hrev
          rfl
        · rfl
      right_inv := by
        rintro (⟨L, hL⟩ | e)
        · rcases L with _ | ⟨e, _ | ⟨f, _ | _⟩⟩
          · have := hL.length_eq; simp at this
          · have := hL.length_eq; simp at this
          · dsimp only
            split_ifs with hrev
            · exact absurd hrev hL.isChain.2.1
            · rfl
          · have := hL.length_eq; simp at this
        · dsimp only
          split_ifs with hrev
          · rfl
          · exact absurd rfl hrev }
  have heq2 : E2 ≃ Nbw Γ 2 u v ⊕ {e : outDarts Γ u // u = v} :=
    heq2_list.trans (Equiv.sumCongr (nbwEquivDartList Γ 2 u v).symm (Equiv.refl _))
  have : Finite (Nbw Γ 2 u v) := finite_nbw hReg.isLocallyFinite 2 u v
  have : Finite {e : outDarts Γ u // u = v} := Subtype.finite
  rw [Nat.card_congr (heq1.trans heq2), Nat.card_sum, nbwCount_def]
  congr 1
  by_cases huv : u = v
  · subst huv
    have heq3 : {e : outDarts Γ u // u = u} ≃ outDarts Γ u := Equiv.subtypeUnivEquiv fun _ => rfl
    rw [Nat.card_congr heq3, Nat.card_coe_set_eq, hReg.ncard_outDarts, ite_eq_left_iff.mpr
      (fun h => absurd rfl h), mul_one]
  · have hemp : IsEmpty {e : outDarts Γ u // u = v} := ⟨fun e => huv e.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), ite_eq_right_iff.mpr (fun h => absurd h huv), mul_zero]

private noncomputable def stepDartListEquiv (Γ : SerreGraph) {r : ℕ} (hr : 2 ≤ r) (u v : Γ.V) :
    (Σ e : outDarts Γ u, {L : List Γ.E // IsNbwDartList Γ r (Γ.tgt e.1) v L}) ≃
      {L : List Γ.E // IsNbwDartList Γ (r + 1) u v L} ⊕
        Σ L' : {L' : List Γ.E // IsNbwDartList Γ (r - 1) u v L'},
          (outDarts Γ u \ {x : Γ.E | L'.1.head? = some x} : Set Γ.E) where
  toFun p := by
    classical
    rcases p with ⟨e, ⟨L, hL⟩⟩
    rcases L with _ | ⟨f, fs⟩
    · have := hL.length_eq; simp at this; omega
    · have hlen := hL.length_eq
      simp only [List.length_cons] at hlen
      have hf_src : Γ.src f = Γ.tgt e.1 := hL.head_src f rfl
      if hrev : f = Γ.rev e.1 then
        have hfs_src : ∀ d ∈ fs.head?, Γ.src d = u := by
          cases fs with
          | nil => simp
          | cons g gs =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
            exact hL.isChain.1.symm.trans ((congrArg Γ.tgt hrev).trans ((Γ.tgt_rev e.1).trans e.2))
        have hfs_last : ∀ d ∈ fs.getLast?, Γ.tgt d = v := by
          cases fs with
          | nil => simp
          | cons g gs =>
            intro d hmem
            apply hL.last_tgt
            rw [List.getLast?_cons_cons]
            exact hmem
        have hfs_null : fs = [] → u = v := by
          intro hnil
          subst hnil
          exact e.2.symm.trans ((Γ.tgt_rev e.1).symm.trans
            ((congrArg Γ.tgt hrev.symm).trans (hL.last_tgt f rfl)))
        have hfs_ch : stepDartIsChain Γ fs := by
          cases fs with
          | nil => trivial
          | cons _ _ => exact hL.isChain.2.2
        have hnot_head : e.1 ∉ ({x : Γ.E | fs.head? = some x} : Set Γ.E) := by
          intro hhead
          cases fs with
          | nil => simp at hhead
          | cons g gs =>
            simp only [Set.mem_ofPred_eq, List.head?_cons, Option.some.injEq] at hhead
            exact hL.isChain.2.1 (hhead.trans ((congrArg Γ.rev hrev).trans (Γ.rev_rev e.1)).symm)
        exact Sum.inr
          ⟨⟨fs,
              { length_eq := by omega
                head_src := hfs_src
                last_tgt := hfs_last
                nil_endpoints := hfs_null
                isChain := hfs_ch }⟩,
            ⟨e.1, e.2, hnot_head⟩⟩
      else
        exact Sum.inl
          ⟨e.1 :: f :: fs,
            { length_eq := by simp; omega
              head_src := by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
                exact e.2
              last_tgt := fun d hmem => by
                rw [List.getLast?_cons_cons] at hmem
                exact hL.last_tgt d hmem
              nil_endpoints := fun h => nomatch h
              isChain := ⟨hf_src.symm, hrev, hL.isChain⟩ }⟩
  invFun :=
    let decodeSucc : (L : List Γ.E) → IsNbwDartList Γ (r + 1) u v L →
        (Σ e : outDarts Γ u, {L : List Γ.E // IsNbwDartList Γ r (Γ.tgt e.1) v L}) := fun
      | [], hL => False.elim (by have h := hL.length_eq; simp at h)
      | [_], hL => False.elim (by have h := hL.length_eq; simp at h; omega)
      | e :: f :: fs, hL =>
        ⟨⟨e, hL.head_src e rfl⟩,
          ⟨f :: fs,
            { length_eq := by have := hL.length_eq; simp at this ⊢; omega
              head_src := by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
                exact hL.isChain.1.symm
              last_tgt := fun d hmem => by
                apply hL.last_tgt
                rw [List.getLast?_cons_cons]
                exact hmem
              nil_endpoints := fun h => nomatch h
              isChain := hL.isChain.2.2 }⟩⟩
    fun
    | Sum.inl ⟨L, hL⟩ => decodeSucc L hL
    | Sum.inr ⟨⟨L', hL'⟩, e⟩ =>
      have hch_ext : stepDartIsChain Γ (Γ.rev e.1 :: L') := by
        cases L' with
        | nil => trivial
        | cons g gs =>
          refine ⟨(Γ.tgt_rev e.1).trans (e.2.1.trans (hL'.head_src g rfl).symm), ?_, hL'.isChain⟩
          intro heq
          apply e.2.2
          simp only [Set.mem_ofPred_eq, List.head?_cons, Option.some.injEq]
          exact heq.trans (Γ.rev_rev e.1)
      have hext_last : ∀ d ∈ (Γ.rev e.1 :: L').getLast?, Γ.tgt d = v := by
        cases L' with
        | nil =>
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, forall_eq']
          exact (Γ.tgt_rev e.1).trans (e.2.1.trans (hL'.nil_endpoints rfl))
        | cons g gs =>
          intro d hmem
          rw [List.getLast?_cons_cons] at hmem
          exact hL'.last_tgt d hmem
      ⟨⟨e.1, e.2.1⟩,
        ⟨Γ.rev e.1 :: L',
          { length_eq := by have := hL'.length_eq; simp [this]; omega
            head_src := by
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
              exact Γ.src_rev e.1
            last_tgt := hext_last
            nil_endpoints := fun h => nomatch h
            isChain := hch_ext }⟩⟩
  left_inv := by
    rintro ⟨e, ⟨L, hL⟩⟩
    rcases L with _ | ⟨f, fs⟩
    · have := hL.length_eq; simp at this; omega
    · dsimp only
      split_ifs with hrev
      · refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext ?_))
        simp [hrev]
      · rfl
  right_inv := by
    classical
    rintro (⟨L, hL⟩ | ⟨⟨L', hL'⟩, e⟩)
    · rcases L with _ | ⟨e, _ | ⟨f, fs⟩⟩
      · have := hL.length_eq; simp at this
      · have := hL.length_eq; simp at this; omega
      · dsimp only
        split_ifs with hrev
        · exact absurd hrev hL.isChain.2.1
        · rfl
    · dsimp only
      split_ifs with hrev
      · rfl
      · exact absurd rfl hrev

private noncomputable def stepPredEquiv (Γ : SerreGraph) {r : ℕ} (hr : 2 ≤ r) (u v : Γ.V) :
    (Σ e : outDarts Γ u, Nbw Γ r (Γ.tgt e.1) v) ≃
      Nbw Γ (r + 1) u v ⊕
        Σ γ' : Nbw Γ (r - 1) u v,
          (outDarts Γ u \ {x : Γ.E | γ'.darts.head? = some x} : Set Γ.E) :=
  (Equiv.sigmaCongrRight (fun e : outDarts Γ u => nbwEquivDartList Γ r (Γ.tgt e.1) v)).trans
    ((stepDartListEquiv Γ hr u v).trans
      (Equiv.sumCongr (nbwEquivDartList Γ (r + 1) u v).symm
        (Equiv.sigmaCongr (nbwEquivDartList Γ (r - 1) u v).symm fun _ =>
          Equiv.subtypeEquivRight fun _ => by simp [nbwEquivDartList, nbwOfDartList_darts])))

private theorem nbwCount_add_one_tsum {Γ : SerreGraph} {q r : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hr : 2 ≤ r) (u v : Γ.V) :
    (∑' w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ r w v) =
      nbwCount Γ (r + 1) u v + q * nbwCount Γ (r - 1) u v := by
  classical
  have : Finite (nbwSupport Γ hReg 1 u) := Finset.finite_toSet _
  have : Finite (outDarts Γ u) := (hReg u).1.to_subtype
  have : ∀ w, Finite (Nbw Γ 1 u w) := fun w => finite_nbw hReg.isLocallyFinite 1 u w
  have : ∀ w, Finite (Nbw Γ r w v) := fun w => finite_nbw hReg.isLocallyFinite r w v
  have : ∀ e : outDarts Γ u, Finite (Nbw Γ r (Γ.tgt e.1) v) := fun _ => inferInstance
  have htsum : (∑' w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ r w v) =
      ∑ w ∈ nbwSupport Γ hReg 1 u, nbwCount Γ 1 u w * nbwCount Γ r w v :=
    tsum_eq_sum fun w hw => by simp [nbwCount_eq_zero_of_notMem_nbwSupport hReg hw]
  have hcard_sigma : (∑ w ∈ nbwSupport Γ hReg 1 u, nbwCount Γ 1 u w * nbwCount Γ r w v) =
      Nat.card (Σ e : outDarts Γ u, Nbw Γ r (Γ.tgt e.1) v) := by
    rw [← Nat.card_congr (stepOutDartEquiv hReg r u v), Nat.card_sigma,
      ← Finset.sum_coe_sort (nbwSupport Γ hReg 1 u) (fun w => nbwCount Γ 1 u w * nbwCount Γ r w v)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.card_prod, nbwCount_def, nbwCount_def]
  have : Finite (Nbw Γ (r + 1) u v) := finite_nbw hReg.isLocallyFinite (r + 1) u v
  have : Finite (Nbw Γ (r - 1) u v) := finite_nbw hReg.isLocallyFinite (r - 1) u v
  have := Fintype.ofFinite (Nbw Γ (r - 1) u v)
  have : ∀ γ' : Nbw Γ (r - 1) u v,
      Finite (outDarts Γ u \ {x : Γ.E | γ'.darts.head? = some x} : Set Γ.E) :=
    fun _ => ((hReg u).1.sdiff).to_subtype
  rw [htsum, hcard_sigma, Nat.card_congr (stepPredEquiv Γ hr u v), Nat.card_sum, nbwCount_def]
  congr 1
  rw [Nat.card_sigma]
  have hfib : ∀ γ' : Nbw Γ (r - 1) u v,
      Nat.card (outDarts Γ u \ {x : Γ.E | γ'.darts.head? = some x} : Set Γ.E) = q := by
    intro γ'
    have hne : γ'.darts ≠ [] := List.ne_nil_of_length_pos (by rw [Nbw.length_darts]; omega)
    let g := γ'.darts.head hne
    have hset : ({x : Γ.E | γ'.darts.head? = some x} : Set Γ.E) = {g} := by
      ext x; rw [List.head?_eq_some_head hne]; simp [g, eq_comm]
    have hmem : g ∈ outDarts Γ u :=
      Path.src_eq_of_mem_head?_darts Γ γ'.path (List.head_mem_head? hne)
    rw [hset, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hmem,
      hReg.ncard_outDarts, Nat.add_sub_cancel]
  simp [hfib, nbwCount_def, mul_comm]

/-- Schur operator-norm bound $1$ (for $r = 0$) or $(q + 1) q^{r - 1}$ (for $r \ge 1$) for $A_r$. -/
@[expose] noncomputable def nbwOpBound {q : ℕ} (r : ℕ) : ℝ :=
  if r = 0 then 1 else ((q + 1) * q ^ (r - 1) : ℝ)

/-- Nonnegativity of `nbwOpBound`. -/
theorem nbwOpBound_nonneg {q : ℕ} (r : ℕ) : 0 ≤ nbwOpBound (q := q) r := by
  dsimp only [nbwOpBound]
  split_ifs <;> positivity

/-- Applying the kernel `nbwMatrix Γ r` sends any `f ∈ ℓ²(V, ℂ)` into `ℓ²(V, ℂ)` with uniform
partial-sum norm bound `(nbwOpBound r * ‖f‖)^2`. -/
theorem nbwOpRaw_memℓp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) (r : ℕ)
    (f : lp (fun _ : Γ.V ↦ ℂ) 2) :
    Memℓp (fun u : Γ.V => ∑' v : Γ.V, nbwMatrix Γ r u v * f v) 2 ∧
      ∀ s : Finset Γ.V,
        ∑ u ∈ s, ‖∑' v : Γ.V, nbwMatrix Γ r u v * f v‖ ^ (2 : ℝ) ≤
          (nbwOpBound (q := q) r * ‖f‖) ^ (2 : ℝ) := by
  classical
  let M : ℝ := nbwOpBound (q := q) r
  have hrow : ∀ u : Γ.V, ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) = M := by
    intro u
    have h := congrArg (Nat.cast : ℕ → ℝ) (sum_nbwCount_nbwSupport hReg r u)
    push_cast at h
    exact h
  have hcol : ∀ v : Γ.V, ∑ u ∈ nbwSupport Γ hReg r v, (nbwCount Γ r u v : ℝ) = M := by
    intro v
    have hsymm : ∀ u : Γ.V, u ∈ nbwSupport Γ hReg r v ↔ v ∈ nbwSupport Γ hReg r u := by
      intro u
      rw [mem_nbwSupport_iff, mem_nbwSupport_iff]
      exact ⟨fun ⟨γ⟩ => ⟨revNbw γ⟩, fun ⟨γ⟩ => ⟨revNbw γ⟩⟩
    calc ∑ u ∈ nbwSupport Γ hReg r v, (nbwCount Γ r u v : ℝ)
        = ∑ u ∈ nbwSupport Γ hReg r v, (nbwCount Γ r v u : ℝ) :=
          Finset.sum_congr rfl fun u _ => by rw [nbwCount_symm]
      _ = M := hrow v
  have hfin_bound : ∀ s : Finset Γ.V,
      ∑ u ∈ s, ‖∑' v : Γ.V, nbwMatrix Γ r u v * f v‖ ^ (2 : ℝ) ≤ (M * ‖f‖) ^ (2 : ℝ) := by
    intro s
    let U : Finset Γ.V := s.biUnion (nbwSupport Γ hReg r)
    have hpt : ∀ u : Γ.V,
        ‖∑' v : Γ.V, nbwMatrix Γ r u v * f v‖ ^ (2 : ℝ) ≤
          M * ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) * ‖f v‖ ^ (2 : ℝ) := by
      intro u
      rw [nbwMatrix_tsum_eq_sum hReg, Real.rpow_two]
      have htri : ‖∑ v ∈ nbwSupport Γ hReg r u, nbwMatrix Γ r u v * f v‖ ≤
          ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) * ‖f v‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_mul, nbwMatrix, Complex.norm_natCast]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (nbwSupport Γ hReg r u)
        (fun v => Real.sqrt (nbwCount Γ r u v : ℝ))
        (fun v => Real.sqrt (nbwCount Γ r u v : ℝ) * ‖f v‖)
      have hrew_lhs : (∑ v ∈ nbwSupport Γ hReg r u,
          Real.sqrt (nbwCount Γ r u v : ℝ) *
            (Real.sqrt (nbwCount Γ r u v : ℝ) * ‖f v‖)) =
          ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) * ‖f v‖ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hrew_r1 : (∑ v ∈ nbwSupport Γ hReg r u, Real.sqrt (nbwCount Γ r u v : ℝ) ^ 2) = M := by
        calc ∑ v ∈ nbwSupport Γ hReg r u, Real.sqrt (nbwCount Γ r u v : ℝ) ^ 2
            = ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) :=
              Finset.sum_congr rfl fun v _ => Real.sq_sqrt (Nat.cast_nonneg _)
          _ = M := hrow u
      have hrew_r2 : (∑ v ∈ nbwSupport Γ hReg r u,
          (Real.sqrt (nbwCount Γ r u v : ℝ) * ‖f v‖) ^ 2) =
          ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) * ‖f v‖ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.rpow_two]
      rw [hrew_lhs, hrew_r1, hrew_r2] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    calc ∑ u ∈ s, ‖∑' v : Γ.V, nbwMatrix Γ r u v * f v‖ ^ (2 : ℝ)
        ≤ ∑ u ∈ s, M * ∑ v ∈ nbwSupport Γ hReg r u, (nbwCount Γ r u v : ℝ) * ‖f v‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = M * ∑ u ∈ s, ∑ v ∈ U, (nbwCount Γ r u v : ℝ) * ‖f v‖ ^ (2 : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          refine Finset.sum_subset (Finset.subset_biUnion_of_mem (nbwSupport Γ hReg r) hu) ?_
          intro v _ hv
          simp [nbwCount_eq_zero_of_notMem_nbwSupport hReg hv]
      _ = M * ∑ v ∈ U, (∑ u ∈ s, (nbwCount Γ r u v : ℝ)) * ‖f v‖ ^ (2 : ℝ) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
      _ ≤ M * ∑ v ∈ U, M * ‖f v‖ ^ (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_)
            (nbwOpBound_nonneg r)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          have hsub : (∑ u ∈ s, (nbwCount Γ r u v : ℝ)) =
              ∑ u ∈ s ∩ nbwSupport Γ hReg r v, (nbwCount Γ r u v : ℝ) := by
            refine (Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_).symm
            have hnot' : u ∉ nbwSupport Γ hReg r v := fun h => hnot (Finset.mem_inter.mpr ⟨hu, h⟩)
            rw [nbwCount_symm, nbwCount_eq_zero_of_notMem_nbwSupport hReg hnot', Nat.cast_zero]
          rw [hsub]
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => Nat.cast_nonneg _).trans_eq (hcol v)
      _ = M ^ 2 * ∑ v ∈ U, ‖f v‖ ^ (2 : ℝ) := by
          rw [← Finset.mul_sum, ← mul_assoc, sq]
      _ ≤ M ^ 2 * ‖f‖ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow (by norm_num) f U) (sq_nonneg M)
      _ = (M * ‖f‖) ^ (2 : ℝ) := by
          rw [Real.rpow_two, Real.rpow_two, mul_pow]
  exact ⟨memℓp_gen' (p := 2) (by simpa using hfin_bound), hfin_bound⟩

/-- The underlying $\mathbb{C}$-linear map of the non-backtracking walk operator $A_r$ on
$\ell^2(V, \mathbb{C})$. -/
@[expose] noncomputable def nbwLinearMap (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (r : ℕ) : lp (fun _ : Γ.V ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 where
  toFun f := ⟨fun u => ∑' v : Γ.V, nbwMatrix Γ r u v * f v, (nbwOpRaw_memℓp hReg r f).1⟩
  map_add' f g := by
    ext u
    simp only [lp.coeFn_add, Pi.add_apply]
    rw [nbwMatrix_tsum_eq_sum hReg, nbwMatrix_tsum_eq_sum hReg, nbwMatrix_tsum_eq_sum hReg,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => mul_add _ _ _
  map_smul' c f := by
    ext u
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [nbwMatrix_tsum_eq_sum hReg, nbwMatrix_tsum_eq_sum hReg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

/-- The non-backtracking walk operator $A_r$ of length `r` acting on $\ell^2(V, \mathbb{C})$ for a
`(q + 1)`-regular Serre graph. -/
@[expose] noncomputable def nbwOp (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1)) (r : ℕ) :
    lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
  (nbwLinearMap Γ hReg r).mkContinuous (nbwOpBound (q := q) r)
    (fun f => lp.norm_le_of_forall_sum_le (by norm_num)
      (mul_nonneg (nbwOpBound_nonneg r) (norm_nonneg f)) (nbwOpRaw_memℓp hReg r f).2)

/-- The adjacency operator $A = A_1$ acting on $\ell^2(V, \mathbb{C})$ for a `(q + 1)`-regular
Serre graph. -/
@[expose] noncomputable def adjOp (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
  nbwOp Γ hReg 1

/-- Pointwise evaluation formula $(A_r f)(u) = \sum_{v \in V} A_r(u, v) f(v)$. -/
theorem nbwOp_apply {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) (r : ℕ)
    (f : lp (fun _ : Γ.V ↦ ℂ) 2) (u : Γ.V) :
    (nbwOp Γ hReg r f) u = ∑' v : Γ.V, nbwMatrix Γ r u v * f v := rfl

/-- Pointwise evaluation formula $(A f)(u) = \sum_{v \in V} A(u, v) f(v)$. -/
theorem adjOp_apply {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (f : lp (fun _ : Γ.V ↦ ℂ) 2) (u : Γ.V) :
    (adjOp Γ hReg f) u = ∑' v : Γ.V, adjMatrix Γ u v * f v := rfl

/-- Zeroth non-backtracking operator $A_0 = I$. -/
@[simp] theorem nbwOp_zero {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    nbwOp Γ hReg 0 = 1 := by
  classical
  ext f u
  rw [nbwOp_apply, one_apply_eq_self]
  have hsingle : ∀ v : Γ.V, v ≠ u → nbwMatrix Γ 0 u v * f v = 0 := fun v hv => by
    simp [nbwMatrix_zero_of_ne hv.symm]
  rw [tsum_eq_single u hsingle]
  simp

/-- Schur norm bound $\|A_r\| \le (q + 1) q^{r - 1}$ for `1 ≤ r`. -/
theorem norm_nbwOp_le {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    {r : ℕ} (hr : 1 ≤ r) :
    ‖nbwOp Γ hReg r‖ ≤ ((q + 1) * q ^ (r - 1) : ℝ) := by
  have h := LinearMap.mkContinuous_norm_le (nbwLinearMap Γ hReg r)
    (nbwOpBound_nonneg (q := q) r)
    (fun f => lp.norm_le_of_forall_sum_le (by norm_num)
      (mul_nonneg (nbwOpBound_nonneg r) (norm_nonneg f)) (nbwOpRaw_memℓp hReg r f).2)
  have hr0 : r ≠ 0 := by omega
  simpa [nbwOp, nbwOpBound, hr0] using h

private noncomputable def deltaLp (Γ : SerreGraph) [DecidableEq Γ.V] (u : Γ.V) (c : ℂ) :
    lp (fun _ : Γ.V ↦ ℂ) 2 :=
  lp.single 2 u c

/-- The adjacency operator $A$ on $\ell^2(V, \mathbb{C})$ is self-adjoint. -/
theorem isSelfAdjoint_adjOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    IsSelfAdjoint (adjOp Γ hReg) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hbasis : ∀ (u v : Γ.V),
      inner ℂ (adjOp Γ hReg (deltaLp Γ u 1)) (deltaLp Γ v 1) =
        inner ℂ (deltaLp Γ u 1) (adjOp Γ hReg (deltaLp Γ v 1)) := by
    intro u v
    have hL : inner ℂ (adjOp Γ hReg (deltaLp Γ u 1)) (deltaLp Γ v 1) = adjMatrix Γ u v := by
      simp only [deltaLp, lp.inner_single_right, RCLike.inner_apply, one_mul, adjOp_apply]
      rw [tsum_eq_single u (fun w hw => by
        simp [hw])]
      simp only [lp.coeFn_single, Pi.single_apply, ↓reduceIte, mul_one, adjMatrix_symm]
      simp [adjMatrix, nbwMatrix]
    have hR : inner ℂ (deltaLp Γ u 1) (adjOp Γ hReg (deltaLp Γ v 1)) = adjMatrix Γ u v := by
      simp only [deltaLp, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, adjOp_apply]
      rw [tsum_eq_single v (fun w hw => by
        simp [hw])]
      simp
    exact hL.trans hR.symm
  have hbasis_sc : ∀ (u v : Γ.V) (a b : ℂ),
      inner ℂ (adjOp Γ hReg (deltaLp Γ u a)) (deltaLp Γ v b) =
        inner ℂ (deltaLp Γ u a) (adjOp Γ hReg (deltaLp Γ v b)) := by
    intro u v a b
    have hsu : deltaLp Γ u a = a • deltaLp Γ u 1 := by
      ext w
      simp only [deltaLp, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
      by_cases hwu : w = u <;> simp [hwu]
    have hsv : deltaLp Γ v b = b • deltaLp Γ v 1 := by
      ext w
      simp only [deltaLp, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
      by_cases hwv : w = v <;> simp [hwv]
    rw [hsu, hsv, map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, hbasis]
  have hsingle_g : ∀ (u : Γ.V) (a : ℂ) (g : lp (fun _ : Γ.V ↦ ℂ) 2),
      inner ℂ (adjOp Γ hReg (deltaLp Γ u a)) g =
        inner ℂ (deltaLp Γ u a) (adjOp Γ hReg g) := by
    intro u a g
    have hg : HasSum (fun v : Γ.V => deltaLp Γ v (g v)) g :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) g
    have hL : HasSum (fun v : Γ.V => inner ℂ (adjOp Γ hReg (deltaLp Γ u a)) (deltaLp Γ v (g v)))
        (inner ℂ (adjOp Γ hReg (deltaLp Γ u a)) g) :=
      hg.map (innerSL ℂ (adjOp Γ hReg (deltaLp Γ u a))) (ContinuousLinearMap.continuous _)
    have hR : HasSum (fun v : Γ.V => inner ℂ (deltaLp Γ u a) (adjOp Γ hReg (deltaLp Γ v (g v))))
        (inner ℂ (deltaLp Γ u a) (adjOp Γ hReg g)) :=
      (hg.map (adjOp Γ hReg) (adjOp Γ hReg).continuous).map
        (innerSL ℂ (deltaLp Γ u a)) (ContinuousLinearMap.continuous _)
    have hL' : HasSum (fun v : Γ.V => inner ℂ (deltaLp Γ u a) (adjOp Γ hReg (deltaLp Γ v (g v))))
        (inner ℂ (adjOp Γ hReg (deltaLp Γ u a)) g) :=
      hL.congr_fun fun v => (hbasis_sc u v a (g v)).symm
    exact hL'.unique hR
  intro f g
  have hf : HasSum (fun u : Γ.V => deltaLp Γ u (f u)) f :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  have hL : HasSum (fun u : Γ.V => inner ℂ (adjOp Γ hReg (deltaLp Γ u (f u))) g)
      (inner ℂ (adjOp Γ hReg f) g) := by
    have hconj : HasSum (fun u : Γ.V => inner ℂ g (adjOp Γ hReg (deltaLp Γ u (f u))))
        (inner ℂ g (adjOp Γ hReg f)) :=
      (hf.map (adjOp Γ hReg) (adjOp Γ hReg).continuous).map
        (innerSL ℂ g) (ContinuousLinearMap.continuous _)
    have hconj' := hconj.map (starRingEnd ℂ) Complex.continuous_conj
    simpa only [Function.comp_def, inner_conj_symm] using hconj'
  have hR : HasSum (fun u : Γ.V => inner ℂ (deltaLp Γ u (f u)) (adjOp Γ hReg g))
      (inner ℂ f (adjOp Γ hReg g)) := by
    have hconj : HasSum (fun u : Γ.V => inner ℂ (adjOp Γ hReg g) (deltaLp Γ u (f u)))
        (inner ℂ (adjOp Γ hReg g) f) :=
      hf.map (innerSL ℂ (adjOp Γ hReg g)) (ContinuousLinearMap.continuous _)
    have hconj' := hconj.map (starRingEnd ℂ) Complex.continuous_conj
    simpa only [Function.comp_def, inner_conj_symm] using hconj'
  have hL' : HasSum (fun u : Γ.V => inner ℂ (deltaLp Γ u (f u)) (adjOp Γ hReg g))
      (inner ℂ (adjOp Γ hReg f) g) :=
    hL.congr_fun fun u => (hsingle_g u (f u) g).symm
  exact hL'.unique hR

/-- Norm bound $\|q^{-1/2} A\| \le q^{1/2} + q^{-1/2}$ for `1 ≤ q`. -/
theorem norm_scaled_adjOp_le {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) :
    ‖((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg‖ ≤
      (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_nn : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hq_pos.le _
  have hadj : ‖adjOp Γ hReg‖ ≤ (q : ℝ) + 1 := by
    simpa [adjOp] using norm_nbwOp_le hReg (r := 1) le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpow_nn]
  calc (q : ℝ) ^ (-(1 / 2 : ℝ)) * ‖adjOp Γ hReg‖
      ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * ((q : ℝ) + 1) := mul_le_mul_of_nonneg_left hadj hpow_nn
    _ = (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ = (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        congr 1; conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]; norm_num

/-- Base-case operator product $A \cdot A_0 = A_1$. -/
theorem adjOp_mul_nbwOp_zero {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    adjOp Γ hReg * nbwOp Γ hReg 0 = nbwOp Γ hReg 1 := by
  rw [nbwOp_zero, mul_one, adjOp]

/-- One-step operator product $A \cdot A_1 = A_2 + (q + 1) A_0$. -/
theorem adjOp_mul_nbwOp_one {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    adjOp Γ hReg * nbwOp Γ hReg 1 =
      nbwOp Γ hReg 2 + ((q : ℂ) + 1) • nbwOp Γ hReg 0 := by
  classical
  ext f u
  simp only [mul_apply_eq_comp, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, nbwOp_zero, one_apply_eq_self]
  rw [adjOp_apply, nbwOp_apply]
  simp_rw [nbwOp_apply]
  rw [adjMatrix_tsum_eq_sum hReg, nbwMatrix_tsum_eq_sum hReg]
  simp_rw [nbwMatrix_tsum_eq_sum hReg]
  let U : Finset Γ.V := (nbwSupport Γ hReg 1 u).biUnion (nbwSupport Γ hReg 1) ∪ {u}
  have h1 : (∑ w ∈ nbwSupport Γ hReg 1 u,
      adjMatrix Γ u w * ∑ v ∈ nbwSupport Γ hReg 1 w, nbwMatrix Γ 1 w v * f v) =
      ∑ v ∈ U, (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ 1 w v) * f v := by
    calc ∑ w ∈ nbwSupport Γ hReg 1 u,
          adjMatrix Γ u w * ∑ v ∈ nbwSupport Γ hReg 1 w, nbwMatrix Γ 1 w v * f v
        = ∑ w ∈ nbwSupport Γ hReg 1 u,
            ∑ v ∈ U, adjMatrix Γ u w * (nbwMatrix Γ 1 w v * f v) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_subset (s₁ := nbwSupport Γ hReg 1 w) (s₂ := U)
            (f := fun v : Γ.V => adjMatrix Γ u w * (nbwMatrix Γ 1 w v * f v))
            ((Finset.subset_biUnion_of_mem (nbwSupport Γ hReg 1) hw).trans
              Finset.subset_union_left) fun v _ hv => ?_
          rw [nbwMatrix_eq_zero_of_notMem_nbwSupport hReg hv, zero_mul, mul_zero]
      _ = ∑ v ∈ U, ∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * (nbwMatrix Γ 1 w v * f v) :=
          Finset.sum_comm
      _ = ∑ v ∈ U, (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ 1 w v) * f v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : (∑ v ∈ nbwSupport Γ hReg 2 u, nbwMatrix Γ 2 u v * f v) =
      ∑ v ∈ U, nbwMatrix Γ 2 u v * f v := by
    refine Finset.sum_subset (fun v hv => ?_) fun v _ hv => by
      rw [nbwMatrix_eq_zero_of_notMem_nbwSupport hReg hv, zero_mul]
    rw [mem_nbwSupport_iff] at hv
    obtain ⟨γ⟩ := hv
    cases hp : γ.path with
    | nil => have := γ.length; simp [hp] at this
    | cons p' e₂ =>
      cases hp' : p' with
      | nil => have := γ.length; simp [hp, hp'] at this
      | cons p'' e₁ =>
        cases hp'' : p'' with
        | cons _ _ => have := γ.length; simp [hp, hp', hp''] at this
        | nil =>
          apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨_, (mem_nbwSupport_iff hReg).mpr
            ⟨⟨Quiver.Hom.toPath e₁, Path.isReduced_toPath Γ _, rfl⟩⟩,
            (mem_nbwSupport_iff hReg).mpr
            ⟨⟨Quiver.Hom.toPath e₂, Path.isReduced_toPath Γ _, rfl⟩⟩⟩
  rw [h1, h2]
  have hu_mem : u ∈ U := Finset.mem_union_right _ (Finset.mem_singleton_self u)
  rw [← Finset.add_sum_erase U _ hu_mem, ← Finset.add_sum_erase U _ hu_mem]
  have hcoeff : ∀ v ∈ U,
      (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ 1 w v) =
        nbwMatrix Γ 2 u v + ((q : ℂ) + 1) * (if u = v then 1 else 0) := by
    intro v _
    have hnat := nbwCount_two_tsum hReg u v
    rw [tsum_eq_sum (s := nbwSupport Γ hReg 1 u) (fun w hw => by
      simp [nbwCount_eq_zero_of_notMem_nbwSupport hReg hw])] at hnat
    have hcast := congrArg (Nat.cast : ℕ → ℂ) hnat
    push_cast at hcast
    simpa [adjMatrix, nbwMatrix] using hcast
  rw [hcoeff u hu_mem, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  have herase : (∑ v ∈ U.erase u,
      (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ 1 w v) * f v) =
      ∑ v ∈ U.erase u, nbwMatrix Γ 2 u v * f v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [hcoeff v (Finset.mem_of_mem_erase hv), ite_eq_right_iff.mpr (fun h => absurd h huv)]
    ring
  rw [herase]; ring

/-- Three-term operator recurrence $A \cdot A_r = A_{r+1} + q A_{r-1}$ for `2 ≤ r`. -/
theorem adjOp_mul_nbwOp_of_two_le {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    {r : ℕ} (hr : 2 ≤ r) :
    adjOp Γ hReg * nbwOp Γ hReg r =
      nbwOp Γ hReg (r + 1) + (q : ℂ) • nbwOp Γ hReg (r - 1) := by
  classical
  ext f u
  simp only [mul_apply_eq_comp, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [adjOp_apply, nbwOp_apply, nbwOp_apply]
  simp_rw [nbwOp_apply]
  rw [adjMatrix_tsum_eq_sum hReg, nbwMatrix_tsum_eq_sum hReg, nbwMatrix_tsum_eq_sum hReg]
  simp_rw [nbwMatrix_tsum_eq_sum hReg]
  let U : Finset Γ.V :=
    (nbwSupport Γ hReg 1 u).biUnion (nbwSupport Γ hReg r) ∪
      nbwSupport Γ hReg (r + 1) u ∪ nbwSupport Γ hReg (r - 1) u
  have h1 : (∑ w ∈ nbwSupport Γ hReg 1 u,
      adjMatrix Γ u w * ∑ v ∈ nbwSupport Γ hReg r w, nbwMatrix Γ r w v * f v) =
      ∑ v ∈ U, (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ r w v) * f v := by
    calc ∑ w ∈ nbwSupport Γ hReg 1 u,
          adjMatrix Γ u w * ∑ v ∈ nbwSupport Γ hReg r w, nbwMatrix Γ r w v * f v
        = ∑ w ∈ nbwSupport Γ hReg 1 u,
            ∑ v ∈ U, adjMatrix Γ u w * (nbwMatrix Γ r w v * f v) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_subset (s₁ := nbwSupport Γ hReg r w) (s₂ := U)
            (f := fun v : Γ.V => adjMatrix Γ u w * (nbwMatrix Γ r w v * f v))
            (((Finset.subset_biUnion_of_mem (nbwSupport Γ hReg r) hw).trans
              Finset.subset_union_left).trans Finset.subset_union_left)
            fun v _ hv => ?_
          rw [nbwMatrix_eq_zero_of_notMem_nbwSupport hReg hv, zero_mul, mul_zero]
      _ = ∑ v ∈ U, ∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * (nbwMatrix Γ r w v * f v) :=
          Finset.sum_comm
      _ = ∑ v ∈ U, (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ r w v) * f v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : (∑ v ∈ nbwSupport Γ hReg (r + 1) u, nbwMatrix Γ (r + 1) u v * f v) =
      ∑ v ∈ U, nbwMatrix Γ (r + 1) u v * f v :=
    Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      fun v _ hv => by rw [nbwMatrix_eq_zero_of_notMem_nbwSupport hReg hv, zero_mul]
  have h3 : (∑ v ∈ nbwSupport Γ hReg (r - 1) u, nbwMatrix Γ (r - 1) u v * f v) =
      ∑ v ∈ U, nbwMatrix Γ (r - 1) u v * f v :=
    Finset.sum_subset Finset.subset_union_right
      fun v _ hv => by rw [nbwMatrix_eq_zero_of_notMem_nbwSupport hReg hv, zero_mul]
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hnat := nbwCount_add_one_tsum hReg hr u v
  rw [tsum_eq_sum (s := nbwSupport Γ hReg 1 u) (fun w hw => by
    simp [nbwCount_eq_zero_of_notMem_nbwSupport hReg hw])] at hnat
  have hcast := congrArg (Nat.cast : ℕ → ℂ) hnat
  push_cast at hcast
  have hcoeff : (∑ w ∈ nbwSupport Γ hReg 1 u, adjMatrix Γ u w * nbwMatrix Γ r w v) =
      nbwMatrix Γ (r + 1) u v + (q : ℂ) * nbwMatrix Γ (r - 1) u v := by
    simpa [adjMatrix, nbwMatrix] using hcast
  rw [hcoeff]; ring

end NonBacktrackingOperators

/-! ### 2. Generating Function and Serre–Chebyshev Representation (Lemmas 2.3 and 2.7) -/

section GeneratingFunctionAndChebyshev

/-- Absolute norm summability of $\sum_{r=0}^\infty t^r A_r$ for `1 ≤ q` and `‖t‖ < q⁻¹`. -/
theorem summable_norm_nbwOp_mul_pow {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    Summable (fun r : ℕ => ‖t ^ r • nbwOp Γ hReg r‖) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqt_nn : 0 ≤ (q : ℝ) * ‖t‖ := mul_nonneg hq_pos.le (norm_nonneg t)
  have hqt_lt : (q : ℝ) * ‖t‖ < 1 := by
    calc (q : ℝ) * ‖t‖ < (q : ℝ) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_left ht hq_pos
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  have hnorm_lt : ‖(q : ℝ) * ‖t‖‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hqt_nn]
  have hgeom : Summable (fun r : ℕ => ((q : ℝ) + 1) / (q : ℝ) * ((q : ℝ) * ‖t‖) ^ r) :=
    (summable_geometric_of_norm_lt_one hnorm_lt).mul_left _
  rw [← summable_nat_add_iff 1] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_smul, norm_pow]
  have hle := norm_nbwOp_le hReg (r := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hle
  calc ‖t‖ ^ (n + 1) * ‖nbwOp Γ hReg (n + 1)‖
      ≤ ‖t‖ ^ (n + 1) * (((q : ℝ) + 1) * (q : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg t) _)
    _ = ((q : ℝ) + 1) / (q : ℝ) * ((q : ℝ) * ‖t‖) ^ (n + 1) := by
        rw [pow_succ', pow_succ']; field_simp [hq_pos.ne']; ring

/-- Norm-convergent summability of $\sum_{r=0}^\infty t^r A_r$ for `1 ≤ q` and `‖t‖ < q⁻¹`. -/
theorem summable_nbwOp_mul_pow {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    Summable (fun r : ℕ => t ^ r • nbwOp Γ hReg r) :=
  (summable_norm_nbwOp_mul_pow hReg hq ht).of_norm

private lemma quadratic_mul_sum_nbwOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (t : ℂ) (N : ℕ) :
    ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
      (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r) =
      (1 - t ^ 2) • (1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t ^ (N + 3) • (adjOp Γ hReg * nbwOp Γ hReg (N + 2) - (q : ℂ) • nbwOp Γ hReg (N + 1)) +
        ((q : ℂ) * t ^ (N + 4)) • nbwOp Γ hReg (N + 2) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hmul :
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
            t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
          (t ^ 0 • nbwOp Γ hReg 0 + t ^ 1 • nbwOp Γ hReg 1 + t ^ 2 • nbwOp Γ hReg 2) =
          nbwOp Γ hReg 0 + t • (nbwOp Γ hReg 1 - adjOp Γ hReg * nbwOp Γ hReg 0) +
            t ^ 2 • (nbwOp Γ hReg 2 - adjOp Γ hReg * nbwOp Γ hReg 1 + (q : ℂ) • nbwOp Γ hReg 0) -
            t ^ 3 • (adjOp Γ hReg * nbwOp Γ hReg 2 - (q : ℂ) • nbwOp Γ hReg 1) +
            ((q : ℂ) * t ^ 4) • nbwOp Γ hReg 2 := by
      simp only [add_mul, mul_add, one_mul, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        pow_zero, pow_one, one_smul, sub_eq_add_neg, smul_add, smul_neg]
      rw [show t * ((q : ℂ) * t ^ 2) = (q : ℂ) * t ^ 3 by ring,
        show t ^ 2 * t = t ^ 3 by ring,
        show t * t = t ^ 2 by ring,
        show t ^ 2 * ((q : ℂ) * t ^ 2) = (q : ℂ) * t ^ 4 by ring,
        mul_comm (t ^ 2) (q : ℂ), mul_comm (t ^ 3) (q : ℂ)]
      abel
    have h2 : nbwOp Γ hReg 2 - adjOp Γ hReg * nbwOp Γ hReg 1 + (q : ℂ) • nbwOp Γ hReg 0 =
        -(1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) := by
      rw [adjOp_mul_nbwOp_one, nbwOp_zero, add_smul, one_smul]
      abel
    rw [hmul, adjOp_mul_nbwOp_zero, sub_self, smul_zero, add_zero, h2, nbwOp_zero,
      sub_smul, one_smul, smul_neg]
    abel
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm :
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
            t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
          (t ^ (k + 3) • nbwOp Γ hReg (k + 3)) =
          t ^ (k + 3) • nbwOp Γ hReg (k + 3) -
            t ^ (k + 4) • (adjOp Γ hReg * nbwOp Γ hReg (k + 3)) +
            ((q : ℂ) * t ^ (k + 5)) • nbwOp Γ hReg (k + 3) := by
      simp only [add_mul, one_mul, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        sub_eq_add_neg, smul_add, smul_neg]
      rw [show t ^ (k + 3) * t = t ^ (k + 4) by rw [pow_succ]; ring,
        show t ^ (k + 3) * ((q : ℂ) * t ^ 2) = (q : ℂ) * t ^ (k + 5) by
          rw [show k + 5 = k + 3 + 2 by omega, pow_add]; ring]
    have hrec_prev : adjOp Γ hReg * nbwOp Γ hReg (k + 2) - (q : ℂ) • nbwOp Γ hReg (k + 1) =
        nbwOp Γ hReg (k + 3) := by
      have h := adjOp_mul_nbwOp_of_two_le hReg (r := k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega] at h
      rw [h]; abel
    rw [hterm, hrec_prev, show k + 1 + 3 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega,
      show k + 1 + 1 = k + 2 by omega, show k + 1 + 4 = k + 5 by omega]
    simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul]
    rw [mul_comm (t ^ (k + 4)) (q : ℂ)]
    abel

private lemma sum_nbwOp_mul_quadratic {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (t : ℂ) (N : ℕ) :
    (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r) *
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) =
      ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
        (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r) := by
  have hcomm : ∀ r : ℕ, Commute (nbwOp Γ hReg r) (adjOp Γ hReg) := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero => rw [nbwOp_zero]; exact Commute.one_left _
    | one => rfl
    | more m ih0 ih1 =>
      cases m with
      | zero =>
        have hsolve : nbwOp Γ hReg 2 =
            adjOp Γ hReg * nbwOp Γ hReg 1 - ((q : ℂ) + 1) • 1 := by
          simpa [nbwOp_zero] using eq_sub_of_add_eq (adjOp_mul_nbwOp_one hReg).symm
        rw [zero_add, hsolve]
        exact Commute.sub_left (Commute.mul_left (Commute.refl _) rfl)
          ((Commute.one_left _).smul_left _)
      | succ j =>
        have hrec := adjOp_mul_nbwOp_of_two_le hReg (r := j + 2) (by omega)
        rw [show j + 2 - 1 = j + 1 by omega] at hrec
        have hsolve : nbwOp Γ hReg (j + 3) =
            adjOp Γ hReg * nbwOp Γ hReg (j + 2) - (q : ℂ) • nbwOp Γ hReg (j + 1) :=
          eq_sub_of_add_eq hrec.symm
        rw [show j + 1 + 2 = j + 3 by omega, hsolve]
        exact Commute.sub_left (Commute.mul_left (Commute.refl _) ih1) (ih0.smul_left _)
  refine Commute.sum_left _ _ _ fun r _ => ?_
  have h1 : Commute (nbwOp Γ hReg r) (1 - t • adjOp Γ hReg) :=
    Commute.sub_right (Commute.one_right _) ((hcomm r).smul_right t)
  exact (h1.add_right ((Commute.one_right _).smul_right ((q : ℂ) * t ^ 2))).smul_left (t ^ r)

private lemma tendsto_mul_left_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) {u : ℕ → E →L[ℂ] E} {L : E →L[ℂ] E} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => A * u n) atTop (𝓝 (A * L)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun n => ‖A‖ * ‖u n - L‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [← mul_sub]
    exact ContinuousLinearMap.opNorm_comp_le A (u n - L)
  · have hsub : Tendsto (fun n => ‖u n - L‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hu)
    simpa using tendsto_const_nhds.mul hsub

private lemma tendsto_mul_right_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℕ → E →L[ℂ] E} {L : E →L[ℂ] E} (hu : Tendsto u atTop (𝓝 L)) (B : E →L[ℂ] E) :
    Tendsto (fun n => u n * B) atTop (𝓝 (L * B)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun n => ‖u n - L‖ * ‖B‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [← sub_mul]
    exact ContinuousLinearMap.opNorm_comp_le (u n - L) B
  · have hsub : Tendsto (fun n => ‖u n - L‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hu)
    simpa using hsub.mul tendsto_const_nhds

/-- Left generating function identity (`Lemma \ref{green}`, eq.
`\eqref{recurrencerelationnbmatrices}`):
$(I - t A + q t^2 I) \sum_{r=0}^\infty t^r A_r = (1 - t^2) I$ for `1 ≤ q` and `‖t‖ < q⁻¹`. -/
theorem nbwOp_generatingFunction_mul {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
      (∑' r : ℕ, t ^ r • nbwOp Γ hReg r) =
      (1 - t ^ 2) • (1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) := by
  let f : ℕ → (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) :=
    fun r => t ^ r • nbwOp Γ hReg r
  have hsum : Summable f := summable_nbwOp_mul_pow hReg hq ht
  have hf0 : Tendsto f atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hf1 : Tendsto (fun N : ℕ => f (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hf0
  have hf2 : Tendsto (fun N : ℕ => f (N + 2)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).mpr hf0
  have hterm1 : Tendsto (fun N : ℕ => t ^ (N + 3) • (adjOp Γ hReg * nbwOp Γ hReg (N + 2) -
      (q : ℂ) • nbwOp Γ hReg (N + 1))) atTop (𝓝 0) := by
    have hrw : (fun N : ℕ => t ^ (N + 3) • (adjOp Γ hReg * nbwOp Γ hReg (N + 2) -
        (q : ℂ) • nbwOp Γ hReg (N + 1))) =
        fun N : ℕ => (t • adjOp Γ hReg) * f (N + 2) - ((q : ℂ) * t ^ 2) • f (N + 1) := by
      ext N : 1; dsimp only [f]
      simp only [smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ]; ring_nf
    have hleft_mul : Tendsto (fun N : ℕ => (t • adjOp Γ hReg) * f (N + 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun N => ContinuousLinearMap.opNorm_comp_le _ _) ?_
      simpa using tendsto_const_nhds.mul hf2.norm
    rw [hrw]
    simpa using hleft_mul.sub (hf1.const_smul ((q : ℂ) * t ^ 2))
  have hterm2 : Tendsto (fun N : ℕ => ((q : ℂ) * t ^ (N + 4)) • nbwOp Γ hReg (N + 2))
      atTop (𝓝 0) := by
    have hrw : (fun N : ℕ => ((q : ℂ) * t ^ (N + 4)) • nbwOp Γ hReg (N + 2)) =
        fun N : ℕ => ((q : ℂ) * t ^ 2) • f (N + 2) := by
      ext N : 1; dsimp only [f]; simp only [smul_smul]; congr 1; ring
    rw [hrw]
    simpa using hf2.const_smul ((q : ℂ) * t ^ 2)
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (1 - t ^ 2) • (1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t ^ (N + 3) • (adjOp Γ hReg * nbwOp Γ hReg (N + 2) - (q : ℂ) • nbwOp Γ hReg (N + 1)) +
        ((q : ℂ) * t ^ (N + 4)) • nbwOp Γ hReg (N + 2))
      atTop (𝓝 ((1 - t ^ 2) • 1)) := by
    simpa using (tendsto_const_nhds.sub hterm1).add hterm2
  have hlim_lhs : Tendsto (fun N : ℕ =>
      ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) * (∑ r ∈ Finset.range (N + 3), f r))
      atTop (𝓝 (((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) * ∑' r : ℕ, f r)) :=
    tendsto_mul_left_clm _ ((tendsto_add_atTop_iff_nat 3).mpr hsum.hasSum.tendsto_sum_nat)
  dsimp only [f] at hlim_lhs
  simp_rw [quadratic_mul_sum_nbwOp hReg t] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Right generating function identity
$(\sum_{r=0}^\infty t^r A_r) (I - t A + q t^2 I) = (1 - t^2) I$ for `1 ≤ q` and `‖t‖ < q⁻¹`. -/
theorem mul_nbwOp_generatingFunction {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    (∑' r : ℕ, t ^ r • nbwOp Γ hReg r) *
      ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) =
      (1 - t ^ 2) • (1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) := by
  have hsum := summable_nbwOp_mul_pow hReg hq ht
  have hlim_lhs : Tendsto (fun N : ℕ =>
      (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r) *
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1))
      atTop (𝓝 ((∑' r : ℕ, t ^ r • nbwOp Γ hReg r) *
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1))) :=
    tendsto_mul_right_clm ((tendsto_add_atTop_iff_nat 3).mpr hsum.hasSum.tendsto_sum_nat) _
  have hlim_rhs : Tendsto (fun N : ℕ =>
      ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
        (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r))
      atTop (𝓝 (((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) * (∑' r : ℕ, t ^ r • nbwOp Γ hReg r))) :=
    tendsto_mul_left_clm _ ((tendsto_add_atTop_iff_nat 3).mpr hsum.hasSum.tendsto_sum_nat)
  have hlim_eq : (fun N : ℕ =>
      (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r) *
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1)) =
      fun N : ℕ =>
        ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
          t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
        (∑ r ∈ Finset.range (N + 3), t ^ r • nbwOp Γ hReg r) :=
    funext fun N => sum_nbwOp_mul_quadratic hReg t N
  rw [hlim_eq] at hlim_lhs
  rw [tendsto_nhds_unique hlim_lhs hlim_rhs]
  exact nbwOp_generatingFunction_mul hReg hq ht

/-- `Ring.inverse` formula for the operator resolvent quadratic
$(I - t A + q t^2 I)^{-1} = (1 - t^2)^{-1} \sum_{r=0}^\infty t^r A_r$ (`Lemma \ref{green}`). -/
theorem ringInverse_nbwOp_quadratic {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    Ring.inverse ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) =
      (1 - t ^ 2)⁻¹ • ∑' r : ℕ, t ^ r • nbwOp Γ hReg r := by
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have ht1 : ‖t‖ < 1 := lt_of_lt_of_le ht (inv_le_one_of_one_le₀ hq_ge)
  have h1t2 : 1 - t ^ 2 ≠ 0 := by
    intro h0
    have ht2 : t ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖t‖ ^ 2 = 1 := by simpa [norm_pow] using congr_arg norm ht2
    nlinarith [norm_nonneg t]
  have hleft : ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) *
      ((1 - t ^ 2)⁻¹ • ∑' r : ℕ, t ^ r • nbwOp Γ hReg r) = 1 := by
    rw [mul_smul_comm, nbwOp_generatingFunction_mul hReg hq ht, smul_smul,
      inv_mul_cancel₀ h1t2, one_smul]
  have hright : ((1 - t ^ 2)⁻¹ • ∑' r : ℕ, t ^ r • nbwOp Γ hReg r) *
      ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) = 1 := by
    rw [smul_mul_assoc, mul_nbwOp_generatingFunction hReg hq ht, smul_smul,
      inv_mul_cancel₀ h1t2, one_smul]
  let u : (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2)ˣ := ⟨_, _, hleft, hright⟩
  exact Ring.inverse_unit u

/-- Scaled `Ring.inverse` form $(1 - t^2) (I - t A + q t^2 I)^{-1} = \sum_{r=0}^\infty t^r A_r$
(`Lemma \ref{green}`, eq. `\eqref{recurrencerelationnbmatrices}`). -/
theorem smul_ringInverse_nbwOp_quadratic {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    (1 - t ^ 2) • Ring.inverse ((1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) -
        t • adjOp Γ hReg + ((q : ℂ) * t ^ 2) • 1) =
      ∑' r : ℕ, t ^ r • nbwOp Γ hReg r := by
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have ht1 : ‖t‖ < 1 := lt_of_lt_of_le ht (inv_le_one_of_one_le₀ hq_ge)
  have h1t2 : 1 - t ^ 2 ≠ 0 := by
    intro h0
    have ht2 : t ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖t‖ ^ 2 = 1 := by simpa [norm_pow] using congr_arg norm ht2
    nlinarith [norm_nonneg t]
  rw [ringInverse_nbwOp_quadratic hReg hq ht, smul_smul, mul_inv_cancel₀ h1t2, one_smul]

/-- On any finite nonempty `(q + 1)`-regular Serre graph (`1 ≤ q`), the operator series
$\sum_{r=0}^\infty t^r A_r$ fails to converge whenever `q⁻¹ ≤ ‖t‖`. -/
theorem not_summable_nbwOp_mul_pow_of_finite {Γ : SerreGraph} [Finite Γ.V] [Nonempty Γ.V]
    {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : (q : ℝ)⁻¹ ≤ ‖t‖) :
    ¬ Summable (fun r : ℕ => t ^ r • nbwOp Γ hReg r) := by
  have := Fintype.ofFinite Γ.V
  intro hsum
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let ones : lp (fun _ : Γ.V ↦ ℂ) 2 := ⟨fun _ => 1,
    memℓp_gen' (p := 2) (C := (Fintype.card Γ.V : ℝ)) fun s => by
      simpa [norm_one, Real.one_rpow] using (Nat.cast_le.mpr s.card_le_univ : (s.card : ℝ) ≤ _)⟩
  have hones_ne : ones ≠ 0 := by
    intro h0
    obtain ⟨v₀⟩ := ‹Nonempty Γ.V›
    have := congr_arg (fun f : lp (fun _ : Γ.V ↦ ℂ) 2 => f v₀) h0
    simp [ones] at this
  have hones_norm_pos : 0 < ‖ones‖ := norm_pos_iff.mpr hones_ne
  have heig : ∀ r : ℕ, 1 ≤ r →
      (nbwOp Γ hReg r) ones = (((q + 1) * q ^ (r - 1) : ℕ) : ℂ) • ones := by
    intro r hr
    ext u
    rw [nbwOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [ones, nbwMatrix, mul_one]
    rw [tsum_fintype]
    have h := congrArg (Nat.cast : ℕ → ℂ) (sum_nbwCount hReg r u)
    simp only [Nat.cast_sum] at h
    rw [ite_eq_right_iff.mpr (fun h0 => by omega)] at h
    exact h
  have hnorm_lim : Tendsto (fun r : ℕ => ‖t ^ r • nbwOp Γ hReg r‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hge : ∀ r : ℕ, 1 ≤ r →
      ((q : ℝ) + 1) / (q : ℝ) ≤ ‖t ^ r • nbwOp Γ hReg r‖ := by
    intro r hr
    have happly : ‖(t ^ r • nbwOp Γ hReg r) ones‖ ≤ ‖t ^ r • nbwOp Γ hReg r‖ * ‖ones‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [smul_apply, heig r hr, smul_smul, norm_smul, norm_mul, norm_pow,
      Complex.norm_natCast] at happly
    have hop : ‖t‖ ^ r * (((q + 1) * q ^ (r - 1) : ℕ) : ℝ) ≤ ‖t ^ r • nbwOp Γ hReg r‖ :=
      le_of_mul_le_mul_right happly hones_norm_pos
    have hqt : 1 ≤ ((q : ℝ) * ‖t‖) ^ r :=
      one_le_pow₀ (by calc (1 : ℝ) = (q : ℝ) * (q : ℝ)⁻¹ := (mul_inv_cancel₀ hq_pos.ne').symm
        _ ≤ (q : ℝ) * ‖t‖ := mul_le_mul_of_nonneg_left ht hq_pos.le)
    calc ((q : ℝ) + 1) / (q : ℝ)
        ≤ ((q : ℝ) + 1) / (q : ℝ) * ((q : ℝ) * ‖t‖) ^ r :=
          le_mul_of_one_le_right (by positivity) hqt
      _ = ‖t‖ ^ r * (((q + 1) * q ^ (r - 1) : ℕ) : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
          simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
            pow_succ']
          field_simp [hq_pos.ne']; ring
      _ ≤ ‖t ^ r • nbwOp Γ hReg r‖ := hop
  have hnorm_lim_shift : Tendsto (fun m : ℕ => ‖t ^ (m + 1) • nbwOp Γ hReg (m + 1)‖)
      atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hnorm_lim
  have hlim_ge : ((q : ℝ) + 1) / (q : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim_shift fun m => hge (m + 1) (by omega)
  have hpos_lhs : (0 : ℝ) < ((q : ℝ) + 1) / (q : ℝ) := by positivity
  linarith

/-- Explicit counterexample at $q = 4$, $t = 1/2$ (and $t = 3/8$) on $K_6$
(`(⊤ : SimpleGraph (Fin 6)).toSerreGraph`, which is $5$-regular with $q = 4$): `t = 1/2` sits on
the boundary `‖t‖ = q⁻¹/²` and `t = 3/8` satisfies `‖t‖ < q⁻¹/²`, yet both have `q⁻¹ ≤ ‖t‖` and
fail operator-norm summability. -/
theorem not_summable_nbwOp_half_complete6 :
    let Γ := (⊤ : SimpleGraph (Fin 6)).toSerreGraph
    let hReg : IsRegular Γ (4 + 1) := by
      have hdeg5 : (⊤ : SimpleGraph (Fin 6)).IsRegularOfDegree 5 := fun v => by
        fin_cases v <;> decide
      simpa using SimpleGraph.isRegular_toSerreGraph hdeg5
    ‖(1 / 2 : ℂ)‖ = (4 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ¬ Summable (fun r : ℕ => (1 / 2 : ℂ) ^ r • nbwOp Γ hReg r) ∧
      ‖(3 / 8 : ℂ)‖ < (4 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ¬ Summable (fun r : ℕ => (3 / 8 : ℂ) ^ r • nbwOp Γ hReg r) := by
  dsimp only
  have : Finite (⊤ : SimpleGraph (Fin 6)).toSerreGraph.V := inferInstanceAs (Finite (Fin 6))
  have : Nonempty (⊤ : SimpleGraph (Fin 6)).toSerreGraph.V := inferInstanceAs (Nonempty (Fin 6))
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hn2 : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by norm_num
  refine ⟨by linarith,
    not_summable_nbwOp_mul_pow_of_finite _ (by omega) (by norm_num [hn1]),
    by linarith,
    not_summable_nbwOp_mul_pow_of_finite _ (by omega) (by norm_num [hn2])⟩

/-- Serre–Chebyshev representation of non-backtracking operators (`Lemma \ref{ArandXrq}`,
eq. `\eqref{Serrechebyshevmoment}`):
$$A_r = q^{r/2} X_{r, q}(q^{-1/2} A)$$
for `1 ≤ q` and all `r : ℕ`. -/
theorem nbwOp_eq_serreChebyshev {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) (r : ℕ) :
    nbwOp Γ hReg r =
      ((q : ℂ) ^ ((r : ℂ) / 2)) •
        Polynomial.aeval (((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg)
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_mul_half : (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hq_ne]; norm_num
  have hc_sq : ((q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2 = (q : ℂ)⁻¹ := by
    rw [sq, ← Complex.cpow_add _ _ hq_ne,
      show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  have hq_pow_add : ∀ a b : ℂ, (q : ℂ) ^ (a + b) = (q : ℂ) ^ a * (q : ℂ) ^ b :=
    fun a b => Complex.cpow_add _ _ hq_ne
  induction r using Nat.twoStepInduction with
  | zero => simp [nbwOp_zero]
  | one =>
    simp only [Nat.cast_one, serreChebyshev_one, aeval_X, smul_smul, hc_mul_half, one_smul, adjOp]
  | more m ih0 ih1 =>
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_ofNat, serreChebyshev_two, serreParamInv_natCast, map_sub,
        map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      have hq1 : (q : ℂ) ^ ((2 : ℂ) / 2) = (q : ℂ) := by norm_num
      rw [hq1, smul_sub, smul_pow, smul_smul, hc_sq, mul_inv_cancel₀ hq_ne, one_smul,
        smul_smul, mul_add, mul_one, mul_inv_cancel₀ hq_ne, sq]
      change nbwOp Γ hReg 2 = adjOp Γ hReg * nbwOp Γ hReg 1 - ((q : ℂ) + 1) • 1
      rw [adjOp_mul_nbwOp_one, nbwOp_zero]
      abel
    | succ k =>
      have hrec := Polynomial.serreChebyshev_add_three ℂ (q : ℕ∞) k
      rw [show k + 1 + 2 = k + 3 by omega, hrec, map_sub, map_mul, aeval_X]
      have hpow3 : (q : ℂ) ^ (((k + 3 : ℕ) : ℂ) / 2) =
          (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ (((k + 2 : ℕ) : ℂ) / 2) := by
        rw [← hq_pow_add]; congr 1; push_cast; ring
      have hpow1 : (q : ℂ) ^ (((k + 3 : ℕ) : ℂ) / 2) =
          (q : ℂ) * (q : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) := by
        conv_rhs => lhs; rw [← Complex.cpow_one (q : ℂ)]
        rw [← hq_pow_add]; congr 1; push_cast; ring
      have hterm1 : ((q : ℂ) ^ (((k + 3 : ℕ) : ℂ) / 2)) •
          (((q : ℂ) ^ (-(1 / 2 : ℂ)) • adjOp Γ hReg) *
            Polynomial.aeval (((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg)
              (Polynomial.serreChebyshev ℂ (q : ℕ∞) (k + 2))) =
          adjOp Γ hReg * nbwOp Γ hReg (k + 2) := by
        rw [hpow3, mul_comm ((q : ℂ) ^ ((1 : ℂ) / 2)), mul_smul, smul_mul_assoc,
          smul_smul ((q : ℂ) ^ ((1 : ℂ) / 2)), hc_mul_half, one_smul, ← mul_smul_comm, ih1]
      have hterm2 : ((q : ℂ) ^ (((k + 3 : ℕ) : ℂ) / 2)) •
          Polynomial.aeval (((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg)
            (Polynomial.serreChebyshev ℂ (q : ℕ∞) (k + 1)) =
          (q : ℂ) • nbwOp Γ hReg (k + 1) := by
        rw [hpow1, mul_smul, ih0]
      rw [smul_sub, hterm1, hterm2]
      have hop := adjOp_mul_nbwOp_of_two_le hReg (r := k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega] at hop
      rw [hop]; abel

end GeneratingFunctionAndChebyshev

end Papers.arxiv_2406_17505
