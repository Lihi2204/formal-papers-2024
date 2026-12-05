module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v1), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16750.DisjointIntervalLightcone
public import Papers.arxiv_2408_16750.GenericSpectrum
public import Papers.arxiv_2408_16750.QubitTransferGap
public import Papers.arxiv_2408_16750.StaircaseChannel
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Intermediate-Time Wire-Grid Reordering and Block Factorization

This module provides the wire-grid topological reordering invariance, block-coordinate
equivalences, iterated staircase channel reduction, and wedge/staircase/core block factorizations
used by `Papers.arxiv_2408_16750.IntermediateLightcone` to prove the intermediate-time Fig. 3
transfer-matrix factorization (`arXiv:2408.16750v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.wireProd_eq_of_pairwise`: topological reordering invariance of
  wire-grid gate products preserving the relative order of wire-sharing gates.
* `Papers.arxiv_2408_16750.coreGateList`, `Papers.arxiv_2408_16750.StrippedConfig`,
  `Papers.arxiv_2408_16750.activeWireEquiv`, `Papers.arxiv_2408_16750.coreTwoIntervalState`,
  `Papers.arxiv_2408_16750.isDensityMatrix_coreTwoIntervalState`: stripped wire coordinates and
  central core density matrix.
* `Papers.arxiv_2408_16750.wireProd_pyramidGateList_factor`,
  `Papers.arxiv_2408_16750.wireProd_wedges_submatrix_threeBlock`,
  `Papers.arxiv_2408_16750.wireCoreState_submatrix_coreBlock`,
  `Papers.arxiv_2408_16750.wireProd_fullStaircases_submatrix_coreBlock`: block-factorization
  building blocks for the Fig. 3 intermediate-time reduction.

## Source correspondence

* Intermediate-time wire-grid circuit decomposition: `\label{fig:rhoA2}`,
  `\label{sec:entanglementchaotic}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Topological Reordering of Wire-Grid Gate Products -/

private lemma wireProd_comm_gate_of_disjoint {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) (a : Fin n × Fin n)
    (L : List (Fin n × Fin n)) (hL : ∀ x ∈ L, x.1 ≠ a.1 ∧ x.2 ≠ a.2) :
    wireProd U n L * wireGate U n a.1 a.2 = wireGate U n a.1 a.2 * wireProd U n L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := hL x (List.mem_cons_self ..)
    rw [wireProd_cons, Matrix.mul_assoc, ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy),
      ← Matrix.mul_assoc, wireGate_comm U n hx.1 hx.2, Matrix.mul_assoc]

/-- Topological reordering invariance for wire-grid circuits: any two permutations of the same
gate list that both place wire-sharing pairs `(a, b)` in strictly increasing order of `v - u`
produce the exact same unitary operator. -/
theorem wireProd_eq_of_pairwise {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) :
    ∀ {L₁ L₂ : List (Fin n × Fin n)}, L₁.Perm L₂ →
      L₁.Pairwise (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) →
      L₂.Pairwise (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) →
      wireProd U n L₁ = wireProd U n L₂
  | [], L₂, hperm, _, _ => by rw [hperm.nil_eq]
  | a :: L₁', L₂, hperm, h1, h2 => by
      rcases List.pairwise_cons.mp h1 with ⟨ha1, h1'⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hperm.subset (List.mem_cons_self ..))
      have hperm' : L₁'.Perm (pre ++ post) :=
        (List.perm_cons a).mp (hperm.trans List.perm_middle)
      have h2_app := List.pairwise_append.mp h2
      have h2_rem : (pre ++ post).Pairwise
          (fun x y ↦ (x.1 = y.1 ∨ x.2 = y.2) → x.2.1 - x.1.1 < y.2.1 - y.1.1) :=
        List.pairwise_append.mpr ⟨h2_app.1, (List.pairwise_cons.mp h2_app.2.1).2,
          fun x hx y hy ↦ h2_app.2.2 x hx y (List.mem_cons_of_mem a hy)⟩
      have hdisj : ∀ x ∈ pre, x.1 ≠ a.1 ∧ x.2 ≠ a.2 := fun x hx ↦ by
        have hxL : x ∈ L₁' := hperm'.mem_iff.mpr (List.mem_append_left post hx)
        have hxa := h2_app.2.2 x hx a (List.mem_cons_self ..); have hax := ha1 x hxL
        exact ⟨fun h1 ↦ by have := hxa (Or.inl h1); have := hax (Or.inl h1.symm); omega,
               fun h2 ↦ by have := hxa (Or.inr h2); have := hax (Or.inr h2.symm); omega⟩
      rw [wireProd_cons, wireProd_append, wireProd_cons, ← Matrix.mul_assoc,
        wireProd_comm_gate_of_disjoint U n a pre hdisj, Matrix.mul_assoc, ← wireProd_append,
        wireProd_eq_of_pairwise U n hperm' h1' h2_rem]

private lemma pairwise_pyramidGateList (n r : ℕ) :
    (pyramidGateList n r).Pairwise
      (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) := by
  rw [pyramidGateList_def, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ ?_, List.pairwise_lt_range.imp fun {k₁ k₂} hlt a ha b hb _ ↦ by
    have := (mem_diagList_iff n k₁ a).mp ha; have := (mem_diagList_iff n k₂ b).mp hb; omega⟩
  rw [diagList_def]
  have hfr : (List.finRange n).Pairwise fun u₁ u₂ : Fin n ↦ u₁.1 < u₂.1 := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using hij
  refine List.Pairwise.filterMap (fun u : Fin n ↦
      if h : u.1 + k < n then some (u, (⟨u.1 + k, h⟩ : Fin n)) else none) ?_ hfr
  intro u₁ u₂ hu a ha b hb hsh
  by_cases h1 : u₁.1 + k < n <;> simp only [h1, ↓reduceDIte, Option.some.injEq, reduceCtorEq] at ha
  by_cases h2 : u₂.1 + k < n <;> simp only [h2, ↓reduceDIte, Option.some.injEq, reduceCtorEq] at hb
  subst ha; subst hb
  rcases hsh with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)

/-- Full left-staircase wire gates connecting `L`-wires in `A_L` to the first `p` gap `R`-wires. -/
def leftFullGateList (l x t : ℕ) : List (Fin (l + x + l) × Fin (l + x + l)) :=
  (List.finRange (min x (2 * t - l))).flatMap fun c ↦
    (List.finRange l).reverse.map fun u ↦ (⟨u.1, by omega⟩, ⟨l + c.1, by omega⟩)

/-- Full right-staircase wire gates connecting the last `p` gap `L`-wires to `R`-wires in `A_R`. -/
def rightFullGateList (l x t : ℕ) : List (Fin (l + x + l) × Fin (l + x + l)) :=
  (List.finRange (min x (2 * t - l))).flatMap fun c ↦
    (List.finRange l).map fun b ↦ (⟨l + x - 1 - c.1, by omega⟩, ⟨l + x + b.1, by omega⟩)

/-- Outer left-interval wedge gates acting solely on `A_L` wires. -/
def wlGateList (l x t : ℕ) : List (Fin (l + x + l) × Fin (l + x + l)) :=
  (pyramidGateList (l + x + l) (2 * t)).filter fun uv ↦ uv.1.1 < l ∧ uv.2.1 < l

/-- Inner gap-region wedge gates acting solely on gap wires. -/
def wgGateList (l x t : ℕ) : List (Fin (l + x + l) × Fin (l + x + l)) :=
  (pyramidGateList (l + x + l) (2 * t)).filter fun uv ↦
    l ≤ uv.1.1 ∧ uv.1.1 < l + x ∧ l ≤ uv.2.1 ∧ uv.2.1 < l + x

/-- Outer right-interval wedge gates acting solely on `A_R` wires. -/
def wrGateList (l x t : ℕ) : List (Fin (l + x + l) × Fin (l + x + l)) :=
  (pyramidGateList (l + x + l) (2 * t)).filter fun uv ↦ l + x ≤ uv.1.1 ∧ l + x ≤ uv.2.1

/-- Remaining core wire gates in `pyramidGateList (l + x + l) (2 * t)` outside the outer interval
wedges and full left/right staircase arms. -/
def coreGateList (l x t : ℕ) : List (Fin (l + x + l) × Fin (l + x + l)) :=
  let p := min x (2 * t - l)
  (pyramidGateList (l + x + l) (2 * t)).filter fun uv ↦
    (uv.1.1 < l ∧ l + p ≤ uv.2.1) ∨ (l ≤ uv.1.1 ∧ uv.1.1 < l + x - p ∧ l + x ≤ uv.2.1)
theorem coreGateList_def (l x t : ℕ) :
    coreGateList l x t =
      let p := min x (2 * t - l)
      (pyramidGateList (l + x + l) (2 * t)).filter fun uv ↦
        (uv.1.1 < l ∧ l + p ≤ uv.2.1) ∨
          (l ≤ uv.1.1 ∧ uv.1.1 < l + x - p ∧ l + x ≤ uv.2.1) := by rfl

private lemma mem_leftFullGateList_iff (l x t : ℕ) (uv : Fin (l + x + l) × Fin (l + x + l)) :
    uv ∈ leftFullGateList l x t ↔
      uv.1.1 < l ∧ l ≤ uv.2.1 ∧ uv.2.1 < l + min x (2 * t - l) := by
  simp only [leftFullGateList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_reverse]
  exact ⟨fun ⟨c, u, huv⟩ ↦ huv ▸ ⟨u.2, by dsimp; omega, by dsimp; omega⟩,
    fun ⟨hu, hv1, hv2⟩ ↦ ⟨⟨uv.2.1 - l, by omega⟩, ⟨uv.1.1, hu⟩,
      Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩⟩

private lemma mem_rightFullGateList_iff (l x t : ℕ) (uv : Fin (l + x + l) × Fin (l + x + l)) :
    uv ∈ rightFullGateList l x t ↔
      l + x - min x (2 * t - l) ≤ uv.1.1 ∧ uv.1.1 < l + x ∧ l + x ≤ uv.2.1 := by
  simp only [rightFullGateList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  exact ⟨fun ⟨c, b, huv⟩ ↦ huv ▸ ⟨by have := c.2; dsimp; omega, by have := c.2; dsimp; omega,
      by have := b.2; dsimp; omega⟩,
    fun ⟨hu1, hu2, hv⟩ ↦ ⟨⟨l + x - 1 - uv.1.1, by omega⟩, ⟨uv.2.1 - (l + x), by omega⟩,
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩⟩

/-- Exact factorization of the full pyramid wire-grid unitary into outer wedges, full left/right
staircase arms, and the central core circuit. -/
theorem wireProd_pyramidGateList_factor {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (l x t : ℕ)
    (hlx : l ≤ x) (ht1 : x < 2 * t) :
    wireProd U (l + x + l) (pyramidGateList (l + x + l) (2 * t)) =
      wireProd U (l + x + l) (wlGateList l x t) *
        wireProd U (l + x + l) (wgGateList l x t) *
        wireProd U (l + x + l) (wrGateList l x t) *
        wireProd U (l + x + l) (leftFullGateList l x t) *
        wireProd U (l + x + l) (rightFullGateList l x t) *
        wireProd U (l + x + l) (coreGateList l x t) := by
  let L_all := wlGateList l x t ++ wgGateList l x t ++ wrGateList l x t ++
    leftFullGateList l x t ++ rightFullGateList l x t ++ coreGateList l x t
  have hpw_pyr := pairwise_pyramidGateList (l + x + l) (2 * t)
  have hfr_lt : ∀ m, (List.finRange m).Pairwise fun a b : Fin m ↦ a.1 < b.1 := fun m ↦ by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using hij
  have hpw_lF : (leftFullGateList l x t).Pairwise
      (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) := by
    rw [leftFullGateList, List.pairwise_flatMap]
    refine ⟨fun c _ ↦ List.Pairwise.map _ (fun {u₁ u₂} hlt _ ↦ by dsimp; omega)
        (List.pairwise_reverse.mpr (hfr_lt l)), (hfr_lt _).imp fun {c₁ c₂} hlt a ha b hb hsh ↦ ?_⟩
    simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨u₁, rfl⟩; rcases hb with ⟨u₂, rfl⟩
    have := u₁.2; have := u₂.2; have := c₁.2; have := c₂.2
    rcases hsh with h1 | h2
    · have := congrArg Fin.val h1; dsimp at this ⊢; omega
    · exact absurd (congrArg Fin.val h2) (by dsimp; omega)
  have hpw_rF : (rightFullGateList l x t).Pairwise
      (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) := by
    rw [rightFullGateList, List.pairwise_flatMap]
    refine ⟨fun c _ ↦ List.Pairwise.map _ (fun {b₁ b₂} hlt _ ↦ by dsimp; omega) (hfr_lt l),
      (hfr_lt _).imp fun {c₁ c₂} hlt a ha b hb hsh ↦ ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨b₁, rfl⟩; rcases hb with ⟨b₂, rfl⟩
    have := b₁.2; have := b₂.2; have := c₁.2; have := c₂.2
    rcases hsh with h1 | h2
    · exact absurd (congrArg Fin.val h1) (by dsimp; omega)
    · have := congrArg Fin.val h2; dsimp at this ⊢; omega
  have hpw_all : L_all.Pairwise
      (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) := by
    simp only [L_all, List.pairwise_append, List.mem_append]
    refine ⟨⟨⟨⟨⟨hpw_pyr.filter _, hpw_pyr.filter _, ?_⟩, hpw_pyr.filter _, ?_⟩,
      hpw_lF, ?_⟩, hpw_rF, ?_⟩, hpw_pyr.filter _, ?_⟩
    · intro a ha b hb hsh
      simp only [wlGateList, wgGateList, List.mem_filter, decide_eq_true_eq] at ha hb
      rcases hsh with h | h <;> (have := congrArg Fin.val h; omega)
    · intro a ha b hb hsh
      simp only [wlGateList, wgGateList, wrGateList, List.mem_filter, decide_eq_true_eq] at ha hb
      rcases ha with ha | ha <;> rcases hsh with h | h <;> (have := congrArg Fin.val h; omega)
    · intro a ha b hb hsh; rw [mem_leftFullGateList_iff] at hb
      simp only [wlGateList, wgGateList, wrGateList, List.mem_filter, decide_eq_true_eq,
        mem_pyramidGateList_iff] at ha
      rcases ha with (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩) | ⟨ha1, ha2⟩ <;>
        rcases hsh with h | h <;> (have := congrArg Fin.val h; omega)
    · intro a ha b hb hsh; rw [mem_rightFullGateList_iff] at hb
      simp only [wlGateList, wgGateList, wrGateList, List.mem_filter, decide_eq_true_eq,
        mem_pyramidGateList_iff, mem_leftFullGateList_iff] at ha
      rcases ha with ((⟨ha1, ha2⟩ | ⟨ha1, ha2⟩) | ⟨ha1, ha2⟩) | ha <;>
        rcases hsh with h | h <;> (have := congrArg Fin.val h; omega)
    · intro a ha b hb hsh
      simp only [coreGateList_def, wlGateList, wgGateList, wrGateList, List.mem_filter,
        decide_eq_true_eq, mem_pyramidGateList_iff, mem_leftFullGateList_iff,
        mem_rightFullGateList_iff] at ha hb
      rcases ha with (((⟨ha1, ha2⟩ | ⟨ha1, ha2⟩) | ⟨ha1, ha2⟩) | ha) | ha <;>
        rcases hb.2 with hb2 | hb2 <;> rcases hsh with h | h <;> (have := congrArg Fin.val h; omega)
  have hnd : ∀ {L : List (Fin (l + x + l) × Fin (l + x + l))},
      L.Pairwise (fun a b ↦ (a.1 = b.1 ∨ a.2 = b.2) → a.2.1 - a.1.1 < b.2.1 - b.1.1) → L.Nodup :=
    fun h ↦ h.imp fun {a b} hab hEq ↦ by subst hEq; have := hab (Or.inl rfl); omega
  have hperm : (pyramidGateList (l + x + l) (2 * t)).Perm L_all := by
    refine (List.perm_ext_iff_of_nodup (hnd hpw_pyr) (hnd hpw_all)).mpr fun uv ↦ ?_
    simp only [L_all, List.mem_append, wlGateList, wgGateList, wrGateList, coreGateList_def,
      List.mem_filter, decide_eq_true_eq, mem_pyramidGateList_iff, mem_leftFullGateList_iff,
      mem_rightFullGateList_iff]
    have hu := uv.1.2; have hv := uv.2.2
    exact ⟨fun _ ↦ by omega, fun h ↦ by rcases h with (((((h | h) | h) | h) | h) | h) <;> omega⟩
  simpa only [L_all, wireProd_append] using
    wireProd_eq_of_pairwise U (l + x + l) hperm hpw_pyr hpw_all

/-! ### 2. Generic Wire-Index Splitting API -/

private def wireGateOn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (u : α) (v : β) :
    Matrix ((α → Fin d) × (β → Fin d)) ((α → Fin d) × (β → Fin d)) ℂ :=
  Matrix.of fun p q ↦
    if (∀ u', u' ≠ u → p.1 u' = q.1 u') ∧ (∀ v', v' ≠ v → p.2 v' = q.2 v')
    then U (p.1 u, p.2 v) (q.2 v, q.1 u) else 0

/-- Equivalence identifying a pair of functions on `α` and `β` with a function on `α ⊕ β`. -/
def sumFunEquiv (α β γ : Type*) : ((α → γ) × (β → γ)) ≃ (α ⊕ β → γ) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv _ := Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  right_inv f := funext fun s ↦ by cases s <;> rfl

/-- Equivalence regrouping two pairs of functions into a pair of functions on disjoint sums. -/
def sumProdEquiv (α₁ α₂ β₁ β₂ γ : Type*) :
    (((α₁ → γ) × (β₁ → γ)) × ((α₂ → γ) × (β₂ → γ))) ≃ ((α₁ ⊕ α₂ → γ) × (β₁ ⊕ β₂ → γ)) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (sumFunEquiv α₁ α₂ γ) (sumFunEquiv β₁ β₂ γ))

/-- Wire-configuration equivalence induced by sum decompositions of left and right wire indices. -/
def wireSplitEquiv {α₁ α₂ β₁ β₂ : Type*} {n d : ℕ}
    (eL : α₁ ⊕ α₂ ≃ Fin n) (eR : β₁ ⊕ β₂ ≃ Fin n) :
    (((α₁ → Fin d) × (β₁ → Fin d)) × ((α₂ → Fin d) × (β₂ → Fin d))) ≃ WireConfig n d :=
  (sumProdEquiv α₁ α₂ β₁ β₂ (Fin d)).trans
    (Equiv.prodCongr (Equiv.arrowCongr eL (Equiv.refl _)) (Equiv.arrowCongr eR (Equiv.refl _)))

private lemma forall_ne_sum_inl_iff {γ₁ γ₂ δ : Type*}
    (f₁ g₁ : γ₁ → δ) (f₂ g₂ : γ₂ → δ) (a : γ₁) :
    (∀ s : γ₁ ⊕ γ₂, s ≠ Sum.inl a → Sum.elim f₁ f₂ s = Sum.elim g₁ g₂ s) ↔
      (∀ i : γ₁, i ≠ a → f₁ i = g₁ i) ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) (fun h' ↦ hi (Sum.inl.inj h')),
      funext fun j ↦ h (Sum.inr j) Sum.inr_ne_inl⟩,
   fun ⟨h1, rfl⟩ s hs ↦ by
     cases s with | inl i => exact h1 i fun h' ↦ hs (h' ▸ rfl) | inr _ => rfl⟩

private lemma forall_ne_sum_inr_iff {γ₁ γ₂ δ : Type*}
    (f₁ g₁ : γ₁ → δ) (f₂ g₂ : γ₂ → δ) (a : γ₂) :
    (∀ s : γ₁ ⊕ γ₂, s ≠ Sum.inr a → Sum.elim f₁ f₂ s = Sum.elim g₁ g₂ s) ↔
      f₁ = g₁ ∧ ∀ j : γ₂, j ≠ a → f₂ j = g₂ j :=
  ⟨fun h ↦ ⟨funext fun i ↦ h (Sum.inl i) Sum.inl_ne_inr,
      fun j hj ↦ h (Sum.inr j) (fun h' ↦ hj (Sum.inr.inj h'))⟩,
   fun ⟨rfl, h2⟩ s hs ↦ by
     cases s with | inl _ => rfl | inr j => exact h2 j fun h' ↦ hs (h' ▸ rfl)⟩

private lemma forall_ne_equiv_iff {γ δ : Type*} {n : ℕ} (e : γ ≃ Fin n)
    (f g : γ → δ) (a : γ) :
    (∀ i : Fin n, i ≠ e a → f (e.symm i) = g (e.symm i)) ↔ ∀ b : γ, b ≠ a → f b = g b :=
  ⟨fun h b hb ↦ by simpa using h (e b) (fun h' ↦ hb (e.injective h')),
   fun h i hi ↦ h (e.symm i) fun h' ↦ hi (by rw [← e.apply_symm_apply i, h'])⟩

private lemma wireGateOn_submatrix_sum_inl {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (u₁ : α₁) (v₁ : β₁) :
    (wireGateOn U (Sum.inl u₁ : α₁ ⊕ α₂) (Sum.inl v₁ : β₁ ⊕ β₂)).submatrix
        (sumProdEquiv α₁ α₂ β₁ β₂ (Fin d)) (sumProdEquiv α₁ α₂ β₁ β₂ (Fin d)) =
      wireGateOn U u₁ v₁ ⊗ₖ
        (1 : Matrix ((α₂ → Fin d) × (β₂ → Fin d)) ((α₂ → Fin d) × (β₂ → Fin d)) ℂ) := by
  ext ⟨⟨pL1, pR1⟩, ⟨pL2, pR2⟩⟩ ⟨⟨qL1, qR1⟩, ⟨qL2, qR2⟩⟩
  simp only [Matrix.submatrix_apply, wireGateOn, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, sumProdEquiv, sumFunEquiv, Equiv.trans_apply, Equiv.prodProdProdComm_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk, Sum.elim_inl, Prod.mk.injEq,
    forall_ne_sum_inl_iff]
  split_ifs <;> simp_all

private lemma wireGateOn_submatrix_sum_inr {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (u₂ : α₂) (v₂ : β₂) :
    (wireGateOn U (Sum.inr u₂ : α₁ ⊕ α₂) (Sum.inr v₂ : β₁ ⊕ β₂)).submatrix
        (sumProdEquiv α₁ α₂ β₁ β₂ (Fin d)) (sumProdEquiv α₁ α₂ β₁ β₂ (Fin d)) =
      (1 : Matrix ((α₁ → Fin d) × (β₁ → Fin d)) ((α₁ → Fin d) × (β₁ → Fin d)) ℂ) ⊗ₖ
        wireGateOn U u₂ v₂ := by
  ext ⟨⟨pL1, pR1⟩, ⟨pL2, pR2⟩⟩ ⟨⟨qL1, qR1⟩, ⟨qL2, qR2⟩⟩
  simp only [Matrix.submatrix_apply, wireGateOn, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, sumProdEquiv, sumFunEquiv, Equiv.trans_apply, Equiv.prodProdProdComm_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk, Sum.elim_inr, Prod.mk.injEq,
    forall_ne_sum_inr_iff]
  split_ifs <;> simp_all

private lemma wireGate_submatrix_arrowCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (eL : α ≃ Fin n) (eR : β ≃ Fin n) (u : α) (v : β) :
    let e := Equiv.prodCongr (Equiv.arrowCongr eL (Equiv.refl (Fin d)))
      (Equiv.arrowCongr eR (Equiv.refl (Fin d)))
    (wireGate U n (eL u) (eR v)).submatrix e e = wireGateOn U u v := by
  intro e; ext ⟨pL, pR⟩ ⟨qL, qR⟩
  simp only [e, Matrix.submatrix_apply, wireGate_apply, wireGateOn, Matrix.of_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply, Function.comp_apply, forall_ne_equiv_iff]

private lemma wireGate_submatrix_wireSplitEquiv_inl {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁]
    {n d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (eL : α₁ ⊕ α₂ ≃ Fin n) (eR : β₁ ⊕ β₂ ≃ Fin n) (u₁ : α₁) (v₁ : β₁) :
    (wireGate U n (eL (Sum.inl u₁)) (eR (Sum.inl v₁))).submatrix
        (wireSplitEquiv eL eR) (wireSplitEquiv eL eR) =
      wireGateOn U u₁ v₁ ⊗ₖ
        (1 : Matrix ((α₂ → Fin d) × (β₂ → Fin d)) ((α₂ → Fin d) × (β₂ → Fin d)) ℂ) := by
  classical
  rw [wireSplitEquiv, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
    wireGate_submatrix_arrowCongr, wireGateOn_submatrix_sum_inl]

private lemma wireGate_submatrix_wireSplitEquiv_inr {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₂] [DecidableEq β₂]
    {n d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (eL : α₁ ⊕ α₂ ≃ Fin n) (eR : β₁ ⊕ β₂ ≃ Fin n) (u₂ : α₂) (v₂ : β₂) :
    (wireGate U n (eL (Sum.inr u₂)) (eR (Sum.inr v₂))).submatrix
        (wireSplitEquiv eL eR) (wireSplitEquiv eL eR) =
      (1 : Matrix ((α₁ → Fin d) × (β₁ → Fin d)) ((α₁ → Fin d) × (β₁ → Fin d)) ℂ) ⊗ₖ
        wireGateOn U u₂ v₂ := by
  classical
  rw [wireSplitEquiv, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
    wireGate_submatrix_arrowCongr, wireGateOn_submatrix_sum_inr]

/-- Any wire-grid gate product supported purely on the left summand of `wireSplitEquiv eL eR`
factors as `V₁ ⊗ₖ 1`. -/
theorem wireProd_submatrix_wireSplitEquiv_inl {α₁ α₂ β₁ β₂ : Type*}
    [Finite α₁] [Finite β₁] [Fintype α₂] [Fintype β₂]
    {n d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (eL : α₁ ⊕ α₂ ≃ Fin n) (eR : β₁ ⊕ β₂ ≃ Fin n) (L : List (Fin n × Fin n))
    (hL : ∀ uv ∈ L, (eL.symm uv.1).isLeft ∧ (eR.symm uv.2).isLeft) :
    ∃ V₁ : Matrix ((α₁ → Fin d) × (β₁ → Fin d)) ((α₁ → Fin d) × (β₁ → Fin d)) ℂ,
      (wireProd U n L).submatrix (wireSplitEquiv eL eR) (wireSplitEquiv eL eR) = V₁ ⊗ₖ 1 := by
  classical
  have := Fintype.ofFinite α₁; have := Fintype.ofFinite β₁
  induction L with
  | nil => exact ⟨1, by rw [wireProd_nil, Matrix.one_kronecker_one]; ext; simp [Matrix.one_apply]⟩
  | cons uv L ih =>
    have huv := hL uv (List.mem_cons_self ..)
    obtain ⟨u₁, hu₁⟩ : ∃ u₁, eL.symm uv.1 = Sum.inl u₁ := by
      cases h : eL.symm uv.1 with | inl a => exact ⟨a, rfl⟩ | inr _ => simp [h] at huv
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, eR.symm uv.2 = Sum.inl v₁ := by
      cases h : eR.symm uv.2 with | inl b => exact ⟨b, rfl⟩ | inr _ => simp [h] at huv
    obtain ⟨V', hV'⟩ := ih fun w hw ↦ hL w (List.mem_cons_of_mem uv hw)
    refine ⟨wireGateOn U u₁ v₁ * V', ?_⟩
    rw [wireProd_cons, ← Matrix.submatrix_mul_equiv _ _ (wireSplitEquiv eL eR)
        (wireSplitEquiv eL eR) (wireSplitEquiv eL eR), hV',
      show uv.1 = eL (Sum.inl u₁) by rw [← hu₁, Equiv.apply_symm_apply],
      show uv.2 = eR (Sum.inl v₁) by rw [← hv₁, Equiv.apply_symm_apply],
      wireGate_submatrix_wireSplitEquiv_inl, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-! ### 3. Stripped Wire Coordinates, Core State, and Iterated Staircase Channel -/

/-- Canonical stripped wire configuration: decoupled maximally mixed wires `(R_{A_L}, L_{A_R})`
paired with the active transfer-matrix legs `(L_{A_L} ∘ Fin.rev, R_{A_R})`. -/
abbrev StrippedConfig (l d : ℕ) : Type :=
  ((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d))

/-- Wire-coordinate equivalence separating the active two-interval legs
`(L_{A_L} ∘ Fin.rev, R_{A_R})` from all remaining wires in `WireConfig (l + x + l) d`. -/
def activeWireEquiv (l x d : ℕ) :
    WireConfig (l + x + l) d ≃
      ((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d)) where
  toFun w :=
    ((fun i : Fin l ↦ w.1 ⟨i.rev.1, by omega⟩, fun j : Fin l ↦ w.2 ⟨l + x + j.1, by omega⟩),
     (fun a : Fin (x + l) ↦ w.1 ⟨l + a.1, by omega⟩, fun b : Fin (l + x) ↦ w.2 ⟨b.1, by omega⟩))
  invFun := fun ⟨⟨L_A, R_A⟩, ⟨L_E, R_E⟩⟩ ↦
    (fun u ↦ if h : u.1 < l then L_A (Fin.rev ⟨u.1, h⟩) else L_E ⟨u.1 - l, by omega⟩,
     fun v ↦ if h : v.1 < l + x then R_E ⟨v.1, h⟩ else R_A ⟨v.1 - (l + x), by omega⟩)
  left_inv w := Prod.ext
    (funext fun u ↦ by
      dsimp only; split_ifs with h
      · exact congrArg w.1 (Fin.ext (by simp [Fin.rev]; omega))
      · exact congrArg w.1 (Fin.ext (by dsimp; omega)))
    (funext fun v ↦ by
      dsimp only; split_ifs with h
      · rfl
      · exact congrArg w.2 (Fin.ext (by dsimp; omega)))
  right_inv := fun ⟨⟨L_A, R_A⟩, ⟨L_E, R_E⟩⟩ ↦
    Prod.ext
      (Prod.ext
        (funext fun i ↦ by
          dsimp only; simp only [i.rev.2, ↓reduceDIte]
          exact congrArg L_A (Fin.ext (by simp [Fin.rev]; omega)))
        (funext fun j ↦ by
          dsimp only; simp only [show ¬ (l + x + j.1 < l + x) by omega, ↓reduceDIte]
          exact congrArg R_A (Fin.ext (by dsimp; omega))))
      (Prod.ext
        (funext fun a ↦ by
          dsimp only; simp only [show ¬ (l + a.1 < l) by omega, ↓reduceDIte]
          exact congrArg L_E (Fin.ext (by dsimp; omega)))
        (funext fun b ↦ by dsimp only; simp only [b.2, ↓reduceDIte]))

@[simp] theorem activeWireEquiv_apply (l x d : ℕ) (w : WireConfig (l + x + l) d) :
    activeWireEquiv l x d w =
      ((fun i : Fin l ↦ w.1 ⟨i.rev.1, by omega⟩, fun j : Fin l ↦ w.2 ⟨l + x + j.1, by omega⟩),
       (fun a : Fin (x + l) ↦ w.1 ⟨l + a.1, by omega⟩,
        fun b : Fin (l + x) ↦ w.2 ⟨b.1, by omega⟩)) := by rfl

@[simp] theorem activeWireEquiv_symm_apply (l x d : ℕ)
    (L_A R_A : Fin l → Fin d) (L_E : Fin (x + l) → Fin d) (R_E : Fin (l + x) → Fin d) :
    (activeWireEquiv l x d).symm ((L_A, R_A), (L_E, R_E)) =
      (fun u ↦ if h : u.1 < l then L_A (Fin.rev ⟨u.1, h⟩) else L_E ⟨u.1 - l, by omega⟩,
       fun v ↦ if h : v.1 < l + x then R_E ⟨v.1, h⟩ else R_A ⟨v.1 - (l + x), by omega⟩) := by rfl

/-- Core two-interval density matrix obtained by evolving the wire-grid initial state by the core
gates `coreGateList l x t` and tracing out all non-active wires (with `Fin.rev` applied to the left
active wires `L_{A_L}` so `leftTransferMatrix U l` acts directly). -/
noncomputable def coreTwoIntervalState {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (l x t : ℕ) :
    Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ :=
  let n := l + x + l
  let r := min (2 * t) n
  let V := wireProd U n (coreGateList l x t)
  let e := activeWireEquiv l x d
  Matrix.partialTraceRight
    ((V * wireCoreState d n r (Nat.min_le_right _ _) * Vᴴ).submatrix e.symm e.symm)
theorem coreTwoIntervalState_def {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (l x t : ℕ) :
    coreTwoIntervalState U l x t =
      let n := l + x + l
      let r := min (2 * t) n
      let V := wireProd U n (coreGateList l x t)
      let e := activeWireEquiv l x d
      Matrix.partialTraceRight
        ((V * wireCoreState d n r (Nat.min_le_right _ _) * Vᴴ).submatrix e.symm e.symm) := by rfl

/-- Helper: conjugate transpose preserves `Matrix.unitaryGroup`. -/
theorem conjTranspose_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) : Wᴴ ∈ Matrix.unitaryGroup α ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW

/-- Helper: Kronecker product preserves `Matrix.unitaryGroup`. -/
theorem kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hB : B ∈ Matrix.unitaryGroup β ℂ) :
    (A ⊗ₖ B) ∈ Matrix.unitaryGroup (α × β) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr <| by
    have hAA : A * Aᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA
    have hBB : B * Bᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hB
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hAA, hBB, Matrix.one_kronecker_one]

/-- Helper: normalized identity matrix `((d : ℝ) ^ k)⁻¹ • 1` is a density matrix. -/
theorem isDensityMatrix_inv_pow_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {d k : ℕ} (hd : 1 ≤ d) (hcard : Fintype.card α = d ^ k) :
    (((d : ℝ) ^ k)⁻¹ • (1 : Matrix α α ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, hcard, RCLike.real_smul_eq_coe_mul]
  push_cast; exact inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))

private lemma isDensityMatrix_coreState {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n r : ℕ), (coreState d n r).IsDensityMatrix
  | n, 0 => by
      rw [coreState_zero_right]
      exact isDensityMatrix_piKronecker fun _ ↦ isDensityMatrix_bellPairState hd
  | 0, _ + 1 => by
      rw [coreState_zero_left]
      exact Matrix.isDensityMatrix_iff.mpr
        ⟨Matrix.PosSemidef.one, by rw [Matrix.trace_one]; simp [CellConfig]⟩
  | m + 1, r + 1 => by
      rw [coreState_succ]
      exact (Matrix.isDensityMatrix_submatrix_equiv (innerShiftEquiv (Fin d) m)).mpr
        (isDensityMatrix_kronecker (isDensityMatrix_coreState hd m r)
          (isDensityMatrix_inv_pow_smul_one hd (by simp [sq])))

/-- `coreTwoIntervalState U l x t` is a valid density matrix whenever `1 ≤ d` and `U` is unitary. -/
theorem isDensityMatrix_coreTwoIntervalState {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (l x t : ℕ) :
    (coreTwoIntervalState U l x t).IsDensityMatrix := by
  rw [coreTwoIntervalState_def]
  set n := l + x + l; set r := min (2 * t) n; set V := wireProd U n (coreGateList l x t)
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (wireProd_mem_unitaryGroup hU n (coreGateList l x t))
  have hρ : (wireCoreState d n r (Nat.min_le_right _ _)).IsDensityMatrix := by
    rw [← coreState_submatrix_wire d n r (Nat.min_le_right _ _)]
    exact (Matrix.isDensityMatrix_submatrix_equiv _).mpr (isDensityMatrix_coreState hd n r)
  have hconj : (V * wireCoreState d n r (Nat.min_le_right _ _) * Vᴴ).IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hρ.posSemidef.mul_mul_conjTranspose_same V, by
      rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul, hρ.trace]⟩
  have hsub := (Matrix.isDensityMatrix_submatrix_equiv (activeWireEquiv l x d).symm).mpr hconj
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hsub.posSemidef.partialTraceRight, by rw [Matrix.trace_partialTraceRight, hsub.trace]⟩

/-- Lift a single-step staircase unitary `W` to act on ancilla wire `c` of `Fin p → Fin d`. -/
noncomputable def liftStaircaseAt {d l p : ℕ}
    (W : Matrix ((Fin l → Fin d) × Fin d) ((Fin l → Fin d) × Fin d) ℂ) (c : Fin p) :
    Matrix ((Fin l → Fin d) × (Fin p → Fin d)) ((Fin l → Fin d) × (Fin p → Fin d)) ℂ :=
  Matrix.of fun r s ↦
    if ∀ c' : Fin p, c' ≠ c → r.2 c' = s.2 c' then W (r.1, r.2 c) (s.1, s.2 c) else 0

@[simp] theorem liftStaircaseAt_apply {d l p : ℕ}
    (W : Matrix ((Fin l → Fin d) × Fin d) ((Fin l → Fin d) × Fin d) ℂ) (c : Fin p)
    (r s : (Fin l → Fin d) × (Fin p → Fin d)) :
    liftStaircaseAt W c r s =
      if ∀ c' : Fin p, c' ≠ c → r.2 c' = s.2 c' then W (r.1, r.2 c) (s.1, s.2 c) else 0 := by rfl

/-- Iterated `p`-step staircase unitary built from single-step staircase operator `W`. -/
noncomputable def iterStaircase {d l : ℕ}
    (W : Matrix ((Fin l → Fin d) × Fin d) ((Fin l → Fin d) × Fin d) ℂ) (p : ℕ) :
    Matrix ((Fin l → Fin d) × (Fin p → Fin d)) ((Fin l → Fin d) × (Fin p → Fin d)) ℂ :=
  ((List.finRange p).map (liftStaircaseAt W)).prod

theorem iterStaircase_def {d l : ℕ}
    (W : Matrix ((Fin l → Fin d) × Fin d) ((Fin l → Fin d) × Fin d) ℂ) (p : ℕ) :
    iterStaircase W p = ((List.finRange p).map (liftStaircaseAt W)).prod := by rfl

private lemma liftStaircaseAt_staircaseGate_eq_wireGateOn {d l p : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a : Fin l) (c : Fin p) :
    liftStaircaseAt (staircaseGate U l a) c = wireGateOn U a c := by
  ext p1 q1; simp only [liftStaircaseAt_apply, staircaseGate_apply, wireGateOn, Matrix.of_apply]
  split_ifs <;> tauto

private lemma liftStaircaseAt_rightStaircaseGate_eq_wireGateOn {d l p : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (b : Fin l) (c : Fin p) :
    liftStaircaseAt (staircaseGate (swapGate d * U * swapGate d) l b) c =
      (wireGateOn U c b).submatrix Prod.swap Prod.swap := by
  rw [← rightStaircaseGate_eq_staircaseGate_swap]
  ext p1 q1; simp only [liftStaircaseAt_apply, rightStaircaseGate_apply, wireGateOn,
    Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs <;> tauto

private lemma liftStaircaseAt_mul {d l p : ℕ} (c : Fin p)
    (A B : Matrix ((Fin l → Fin d) × Fin d) ((Fin l → Fin d) × Fin d) ℂ) :
    liftStaircaseAt (p := p) (A * B) c =
      liftStaircaseAt (p := p) A c * liftStaircaseAt (p := p) B c := by
  let eUpd : ((Fin l → Fin d) × Fin d) × ({c' : Fin p // c' ≠ c} → Fin d) ≃
      ((Fin l → Fin d) × (Fin p → Fin d)) :=
    { toFun := fun ⟨⟨a, z⟩, g⟩ ↦ (a, fun c' ↦ if h : c' = c then z else g ⟨c', h⟩)
      invFun := fun ⟨a, u⟩ ↦ ((a, u c), fun c' ↦ u c'.1)
      left_inv := fun ⟨⟨a, z⟩, g⟩ ↦ Prod.ext (Prod.ext rfl (by simp))
        (funext fun ⟨c', hc'⟩ ↦ by simp [hc'])
      right_inv := fun ⟨a, u⟩ ↦ Prod.ext rfl (funext fun c' ↦ by by_cases h : c' = c <;> simp [h]) }
  have hsub : ∀ M : Matrix ((Fin l → Fin d) × Fin d) _ ℂ,
      (liftStaircaseAt (p := p) M c).submatrix eUpd eUpd = M ⊗ₖ 1 := fun M ↦ by
    ext ⟨p1, g1⟩ ⟨p2, g2⟩
    simp only [Matrix.submatrix_apply, liftStaircaseAt_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, eUpd, Equiv.coe_fn_mk, ↓reduceDIte]
    have hiff : (∀ c' : Fin p, c' ≠ c →
        (if h : c' = c then p1.2 else g1 ⟨c', h⟩) = (if h : c' = c then p2.2 else g2 ⟨c', h⟩)) ↔
        g1 = g2 :=
      ⟨fun h ↦ funext fun ⟨c', hc'⟩ ↦ by simpa [hc'] using h c' hc',
       fun h c' hc' ↦ by simp [hc', h]⟩
    simp only [hiff]; split_ifs <;> simp
  have hEq : (liftStaircaseAt (A * B) c).submatrix eUpd eUpd =
      (liftStaircaseAt A c * liftStaircaseAt B c).submatrix eUpd eUpd := by
    rw [← Matrix.submatrix_mul_equiv _ _ eUpd eUpd eUpd, hsub, hsub, hsub,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simpa [Matrix.submatrix_submatrix] using congrArg (fun M ↦ M.submatrix eUpd.symm eUpd.symm) hEq

private lemma liftStaircaseAt_one {d l p : ℕ} (c : Fin p) :
    liftStaircaseAt (p := p) (1 : Matrix ((Fin l → Fin d) × Fin d) _ ℂ) c = 1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [liftStaircaseAt_apply, Matrix.one_apply, Prod.mk.injEq]
  have hiff : u = v ↔ (∀ c' : Fin p, c' ≠ c → u c' = v c') ∧ u c = v c :=
    ⟨fun h ↦ ⟨fun _ _ ↦ congr_fun h _, congr_fun h c⟩,
     fun ⟨h1, h2⟩ ↦ funext fun c' ↦ if hc' : c' = c then hc' ▸ h2 else h1 c' hc'⟩
  simp only [hiff]; split_ifs <;> tauto

/-- Every bipartite matrix decomposes as a finite sum of Kronecker products. -/
theorem matrix_eq_sum_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × β) (α × β) ℂ) :
    X = ∑ p₁ : α, ∑ q₁ : α,
      (Matrix.single p₁ q₁ (1 : ℂ)) ⊗ₖ Matrix.of (fun p₂ q₂ ↦ X (p₁, p₂) (q₁, q₂)) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single a₁ (fun p₁ _ h ↦ Finset.sum_eq_zero fun q₁ _ ↦ by
      simp [h]) (by simp),
    Finset.sum_eq_single b₁ (fun q₁ _ h ↦ by simp [h]) (by simp)]
  simp

/-! ### 4. Three-Block Wedge, Core-State, and Full-Staircase Factorizations -/

/-- Index equivalence grouping `Fin (l + x + l)` into `(A_L ⊕ A_R) ⊕ gap`. -/
def threeBlockIdxEquiv (l x : ℕ) : (Fin l ⊕ Fin l) ⊕ Fin x ≃ Fin (l + x + l) where
  toFun := Sum.elim (Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨l + x + j.1, by omega⟩))
    (fun m ↦ ⟨l + m.1, by omega⟩)
  invFun k :=
    if h1 : k.1 < l then Sum.inl (Sum.inl ⟨k.1, h1⟩)
    else if h2 : k.1 < l + x then Sum.inr ⟨k.1 - l, by omega⟩
    else Sum.inl (Sum.inr ⟨k.1 - (l + x), by omega⟩)
  left_inv s := by
    rcases s with (i | j) | m
    · simp [i.2]
    · simp only [Sum.elim_inl, Sum.elim_inr, show ¬ (l + x + j.1 < l) by omega,
        show ¬ (l + x + j.1 < l + x) by omega, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
    · simp only [Sum.elim_inr, show ¬ (l + m.1 < l) by omega, show l + m.1 < l + x by omega,
        ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv k := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext (by dsimp; omega)

/-- Wire-coordinate equivalence separating `(A_L × A_R)` wires from gap wires. -/
def wireThreeBlockEquiv (l x d : ℕ) :
    (WireConfig l d × WireConfig l d) × WireConfig x d ≃ WireConfig (l + x + l) d :=
  (Equiv.prodCongr (sumProdEquiv (Fin l) (Fin l) (Fin l) (Fin l) (Fin d)) (Equiv.refl _)).trans
    (wireSplitEquiv (threeBlockIdxEquiv l x) (threeBlockIdxEquiv l x))

@[simp] theorem wireThreeBlockEquiv_apply (l x d : ℕ)
    (L1 R1 L2 R2 : Fin l → Fin d) (Lg Rg : Fin x → Fin d) :
    wireThreeBlockEquiv l x d (((L1, R1), (L2, R2)), (Lg, Rg)) =
      (fun u ↦ if h1 : u.1 < l then L1 ⟨u.1, h1⟩
        else if h2 : u.1 < l + x then Lg ⟨u.1 - l, by omega⟩ else L2 ⟨u.1 - (l + x), by omega⟩,
       fun v ↦ if h1 : v.1 < l then R1 ⟨v.1, h1⟩
        else if h2 : v.1 < l + x then Rg ⟨v.1 - l, by omega⟩
        else R2 ⟨v.1 - (l + x), by omega⟩) := by
  refine Prod.ext (funext fun u ↦ ?_) (funext fun v ↦ ?_) <;>
    (simp only [wireThreeBlockEquiv, wireSplitEquiv, threeBlockIdxEquiv, sumProdEquiv, sumFunEquiv,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodProdProdComm_apply,
      Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Function.comp_apply]; split_ifs <;> rfl)

/-- Compatibility between `cellToWireEquiv` and `threeBlockEquiv`. -/
theorem cellToWire_threeBlock {l x d : ℕ}
    (z : (CellConfig l d × CellConfig l d) × CellConfig x d) :
    cellToWireEquiv (l + x + l) d (threeBlockEquiv l x l (Fin d × Fin d) z) =
      wireThreeBlockEquiv l x d
        ((cellToWireEquiv l d z.1.1, cellToWireEquiv l d z.1.2), cellToWireEquiv x d z.2) := by
  rcases z with ⟨⟨σ₁, σ₂⟩, μ⟩
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    (simp only [cellToWireEquiv_apply, wireThreeBlockEquiv_apply, threeBlockEquiv_apply];
      split_ifs <;> rfl)

/-- The three outer wedge products factor as a tensor product `(WL ⊗ₖ WR) ⊗ₖ WG` of local unitaries
in `wireThreeBlockEquiv` coordinates. -/
theorem wireProd_wedges_submatrix_threeBlock {d l x t : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    ∃ (WL WR : Matrix (WireConfig l d) (WireConfig l d) ℂ)
      (WG : Matrix (WireConfig x d) (WireConfig x d) ℂ),
      WL ∈ Matrix.unitaryGroup (WireConfig l d) ℂ ∧
      WR ∈ Matrix.unitaryGroup (WireConfig l d) ℂ ∧
      WG ∈ Matrix.unitaryGroup (WireConfig x d) ℂ ∧
      (wireProd U (l + x + l) (wlGateList l x t) *
        wireProd U (l + x + l) (wgGateList l x t) *
        wireProd U (l + x + l) (wrGateList l x t)).submatrix
          (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d) =
        (WL ⊗ₖ WR) ⊗ₖ WG := by
  classical
  let eIdx := threeBlockIdxEquiv l x
  let eLR := sumProdEquiv (Fin l) (Fin l) (Fin l) (Fin l) (Fin d)
  let _ : DecidableEq ((WireConfig l d × WireConfig l d) × WireConfig x d) := Classical.decEq _
  have hfold : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (L : List (Fin (l + x + l) × Fin (l + x + l)))
      (f : Fin (l + x + l) × Fin (l + x + l) → Matrix α α ℂ)
      (embed : Matrix α α ℂ →
        Matrix ((WireConfig l d × WireConfig l d) × WireConfig x d)
          ((WireConfig l d × WireConfig l d) × WireConfig x d) ℂ),
      embed 1 = 1 → (∀ A B, embed (A * B) = embed A * embed B) →
      (∀ uv ∈ L, f uv ∈ Matrix.unitaryGroup α ℂ ∧
        (wireGate U (l + x + l) uv.1 uv.2).submatrix (wireThreeBlockEquiv l x d)
          (wireThreeBlockEquiv l x d) = embed (f uv)) →
      ∃ W ∈ Matrix.unitaryGroup α ℂ,
        (wireProd U (l + x + l) L).submatrix (wireThreeBlockEquiv l x d)
          (wireThreeBlockEquiv l x d) = embed W := by
    intro α _ _ L f embed h1 hmul hstep
    induction L with
    | nil => exact ⟨1, one_mem _, by rw [wireProd_nil, h1]; ext; simp [Matrix.one_apply]⟩
    | cons uv L ih =>
      have huv := hstep uv (List.mem_cons_self ..)
      obtain ⟨W', hW', hEq⟩ := ih fun w hw ↦ hstep w (List.mem_cons_of_mem uv hw)
      refine ⟨f uv * W', mul_mem huv.1 hW', ?_⟩
      rw [wireProd_cons, ← Matrix.submatrix_mul_equiv _ _ (wireThreeBlockEquiv l x d)
        (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d), huv.2, hEq, hmul]
  have hwg_eq : ∀ {m} (u v : Fin m), wireGateOn U u v = wireGate U m u v := fun u v ↦ by
    ext; simp [wireGateOn, wireGate_apply]
  obtain ⟨WL, hWL, hWL_eq⟩ := hfold (wlGateList l x t)
    (fun uv ↦ if hl : 0 < l then
      wireGate U l ⟨uv.1.1 % l, Nat.mod_lt _ hl⟩ ⟨uv.2.1 % l, Nat.mod_lt _ hl⟩ else 1)
    (fun M ↦ (M ⊗ₖ (1 : Matrix (WireConfig l d) _ ℂ)) ⊗ₖ (1 : Matrix (WireConfig x d) _ ℂ))
    (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]; ext; simp [Matrix.one_apply])
    (fun A B ↦ by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one])
    (fun uv huv ↦ by
      simp only [wlGateList, List.mem_filter, decide_eq_true_eq] at huv
      have hl : 0 < l := by omega
      simp only [hl, ↓reduceDIte]
      have hu : uv.1 = eIdx (Sum.inl (Sum.inl ⟨uv.1.1 % l, Nat.mod_lt _ hl⟩)) :=
        Fin.ext (by simp [eIdx, threeBlockIdxEquiv, Nat.mod_eq_of_lt huv.2.1])
      have hv : uv.2 = eIdx (Sum.inl (Sum.inl ⟨uv.2.1 % l, Nat.mod_lt _ hl⟩)) :=
        Fin.ext (by simp [eIdx, threeBlockIdxEquiv, Nat.mod_eq_of_lt huv.2.2])
      refine ⟨wireGate_mem_unitaryGroup hU l _ _, ?_⟩
      conv_lhs => rw [hu, hv]
      rw [wireThreeBlockEquiv, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
        wireGate_submatrix_wireSplitEquiv_inl]
      ext ⟨pA, pG⟩ ⟨qA, qG⟩
      have h1 := congrArg (fun M ↦ M pA qA)
        (wireGateOn_submatrix_sum_inl (α₂ := Fin l) (β₂ := Fin l) U
          ⟨uv.1.1 % l, Nat.mod_lt _ hl⟩ ⟨uv.2.1 % l, Nat.mod_lt _ hl⟩)
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, hwg_eq] at h1 ⊢
      rw [h1])
  obtain ⟨WG, hWG, hWG_eq⟩ := hfold (wgGateList l x t)
    (fun uv ↦ if hx : 0 < x then
      wireGate U x ⟨(uv.1.1 - l) % x, Nat.mod_lt _ hx⟩ ⟨(uv.2.1 - l) % x, Nat.mod_lt _ hx⟩ else 1)
    (fun M ↦ ((1 : Matrix (WireConfig l d) _ ℂ) ⊗ₖ (1 : Matrix (WireConfig l d) _ ℂ)) ⊗ₖ M)
    (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]; ext; simp [Matrix.one_apply])
    (fun A B ↦ by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one])
    (fun uv huv ↦ by
      simp only [wgGateList, List.mem_filter, decide_eq_true_eq] at huv
      have hx : 0 < x := by omega
      simp only [hx, ↓reduceDIte]
      have hu : uv.1 = eIdx (Sum.inr ⟨(uv.1.1 - l) % x, Nat.mod_lt _ hx⟩) :=
        Fin.ext (by simp only [eIdx, threeBlockIdxEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
          Nat.mod_eq_of_lt (by omega : uv.1.1 - l < x)]; omega)
      have hv : uv.2 = eIdx (Sum.inr ⟨(uv.2.1 - l) % x, Nat.mod_lt _ hx⟩) :=
        Fin.ext (by simp only [eIdx, threeBlockIdxEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
          Nat.mod_eq_of_lt (by omega : uv.2.1 - l < x)]; omega)
      refine ⟨wireGate_mem_unitaryGroup hU x _ _, ?_⟩
      conv_lhs => rw [hu, hv]
      rw [wireThreeBlockEquiv, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
        wireGate_submatrix_wireSplitEquiv_inr]
      ext ⟨pA, pG⟩ ⟨qA, qG⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hwg_eq])
  obtain ⟨WR, hWR, hWR_eq⟩ := hfold (wrGateList l x t)
    (fun uv ↦ if hl : 0 < l then
      wireGate U l ⟨(uv.1.1 - (l + x)) % l, Nat.mod_lt _ hl⟩
        ⟨(uv.2.1 - (l + x)) % l, Nat.mod_lt _ hl⟩ else 1)
    (fun M ↦ ((1 : Matrix (WireConfig l d) _ ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix (WireConfig x d) _ ℂ))
    (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]; ext; simp [Matrix.one_apply])
    (fun A B ↦ by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one])
    (fun uv huv ↦ by
      simp only [wrGateList, List.mem_filter, decide_eq_true_eq] at huv
      have hu1 := uv.1.2; have hv1 := uv.2.2
      have hl : 0 < l := by omega
      simp only [hl, ↓reduceDIte]
      have hu : uv.1 = eIdx (Sum.inl (Sum.inr
          ⟨(uv.1.1 - (l + x)) % l, Nat.mod_lt _ hl⟩)) :=
        Fin.ext (by simp only [eIdx, threeBlockIdxEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
          Sum.elim_inr, Nat.mod_eq_of_lt (by omega : uv.1.1 - (l + x) < l)]; omega)
      have hv : uv.2 = eIdx (Sum.inl (Sum.inr
          ⟨(uv.2.1 - (l + x)) % l, Nat.mod_lt _ hl⟩)) :=
        Fin.ext (by simp only [eIdx, threeBlockIdxEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
          Sum.elim_inr, Nat.mod_eq_of_lt (by omega : uv.2.1 - (l + x) < l)]; omega)
      refine ⟨wireGate_mem_unitaryGroup hU l _ _, ?_⟩
      conv_lhs => rw [hu, hv]
      rw [wireThreeBlockEquiv, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
        wireGate_submatrix_wireSplitEquiv_inl]
      ext ⟨pA, pG⟩ ⟨qA, qG⟩
      have h1 := congrArg (fun M ↦ M pA qA)
        (wireGateOn_submatrix_sum_inr (α₁ := Fin l) (β₁ := Fin l) U
          ⟨(uv.1.1 - (l + x)) % l, Nat.mod_lt _ hl⟩
          ⟨(uv.2.1 - (l + x)) % l, Nat.mod_lt _ hl⟩)
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, hwg_eq] at h1 ⊢
      rw [h1])
  refine ⟨WL, WR, WG, hWL, hWR, hWG, ?_⟩
  rw [← Matrix.submatrix_mul_equiv _ _ (wireThreeBlockEquiv l x d)
      (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d),
    ← Matrix.submatrix_mul_equiv _ _ (wireThreeBlockEquiv l x d)
      (wireThreeBlockEquiv l x d) (wireThreeBlockEquiv l x d),
    hWL_eq, hWG_eq, hWR_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- Left-wire index partition into `(active L_AL ⊕ core L_gap) ⊕ (full-arm L_gap ⊕ L_AR)`. -/
def coreLeftIdxEquiv (l x p : ℕ) (hp : p ≤ x) :
    (Fin l ⊕ Fin (x - p)) ⊕ (Fin p ⊕ Fin l) ≃ Fin (l + x + l) where
  toFun := Sum.elim
    (Sum.elim (fun a ↦ ⟨a.rev.1, by omega⟩) (fun k ↦ ⟨l + k.1, by omega⟩))
    (Sum.elim (fun c ↦ ⟨l + x - 1 - c.1, by omega⟩) (fun j ↦ ⟨l + x + j.1, by omega⟩))
  invFun u :=
    if h1 : u.1 < l then Sum.inl (Sum.inl (Fin.rev ⟨u.1, h1⟩))
    else if h2 : u.1 < l + x - p then Sum.inl (Sum.inr ⟨u.1 - l, by omega⟩)
    else if h3 : u.1 < l + x then Sum.inr (Sum.inl ⟨l + x - 1 - u.1, by omega⟩)
    else Sum.inr (Sum.inr ⟨u.1 - (l + x), by omega⟩)
  left_inv s := by
    rcases s with (a | k) | (c | j)
    · simp only [Sum.elim_inl, a.rev.2, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by simp [Fin.rev]; omega))
    · simp only [Sum.elim_inl, Sum.elim_inr, show ¬ (l + k.1 < l) by omega,
        show l + k.1 < l + x - p by omega, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
    · have hc := c.2
      simp only [Sum.elim_inr, Sum.elim_inl, show ¬ (l + x - 1 - c.1 < l) by omega,
        show ¬ (l + x - 1 - c.1 < l + x - p) by omega, show l + x - 1 - c.1 < l + x by omega,
        ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · simp only [Sum.elim_inr, show ¬ (l + x + j.1 < l) by omega,
        show ¬ (l + x + j.1 < l + x - p) by omega, show ¬ (l + x + j.1 < l + x) by omega,
        ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  right_inv u := by
    dsimp only; split_ifs with h1 h2 h3
    · exact Fin.ext (by simp [Fin.rev]; omega)
    all_goals exact Fin.ext (by dsimp; omega)

@[simp] theorem coreLeftIdxEquiv_symm_apply (l x p : ℕ) (hp : p ≤ x) (u : Fin (l + x + l)) :
    (coreLeftIdxEquiv l x p hp).symm u =
      if h1 : u.1 < l then Sum.inl (Sum.inl (Fin.rev ⟨u.1, h1⟩))
      else if h2 : u.1 < l + x - p then Sum.inl (Sum.inr ⟨u.1 - l, by omega⟩)
      else if h3 : u.1 < l + x then Sum.inr (Sum.inl ⟨l + x - 1 - u.1, by omega⟩)
      else Sum.inr (Sum.inr ⟨u.1 - (l + x), by omega⟩) := by rfl

/-- Right-wire index partition into `(active R_AR ⊕ core R_gap) ⊕ (full-arm R_gap ⊕ R_AL)`. -/
def coreRightIdxEquiv (l x p : ℕ) (hp : p ≤ x) :
    (Fin l ⊕ Fin (x - p)) ⊕ (Fin p ⊕ Fin l) ≃ Fin (l + x + l) where
  toFun := Sum.elim
    (Sum.elim (fun j ↦ ⟨l + x + j.1, by omega⟩) (fun k ↦ ⟨l + p + k.1, by omega⟩))
    (Sum.elim (fun c ↦ ⟨l + c.1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩))
  invFun v :=
    if h1 : v.1 < l then Sum.inr (Sum.inr ⟨v.1, h1⟩)
    else if h2 : v.1 < l + p then Sum.inr (Sum.inl ⟨v.1 - l, by omega⟩)
    else if h3 : v.1 < l + x then Sum.inl (Sum.inr ⟨v.1 - (l + p), by omega⟩)
    else Sum.inl (Sum.inl ⟨v.1 - (l + x), by omega⟩)
  left_inv s := by
    rcases s with (j | k) | (c | i)
    · simp only [Sum.elim_inl, show ¬ (l + x + j.1 < l) by omega,
        show ¬ (l + x + j.1 < l + p) by omega, show ¬ (l + x + j.1 < l + x) by omega, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · simp only [Sum.elim_inl, Sum.elim_inr, show ¬ (l + p + k.1 < l) by omega,
        show ¬ (l + p + k.1 < l + p) by omega, show l + p + k.1 < l + x by omega, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
    · simp only [Sum.elim_inr, Sum.elim_inl, show ¬ (l + c.1 < l) by omega,
        show l + c.1 < l + p by omega, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · simp [i.2]
  right_inv v := by
    dsimp only; split_ifs with h1 h2 h3
    · rfl
    all_goals exact Fin.ext (by dsimp; omega)

@[simp] theorem coreRightIdxEquiv_symm_apply (l x p : ℕ) (hp : p ≤ x) (v : Fin (l + x + l)) :
    (coreRightIdxEquiv l x p hp).symm v =
      if h1 : v.1 < l then Sum.inr (Sum.inr ⟨v.1, h1⟩)
      else if h2 : v.1 < l + p then Sum.inr (Sum.inl ⟨v.1 - l, by omega⟩)
      else if h3 : v.1 < l + x then Sum.inl (Sum.inr ⟨v.1 - (l + p), by omega⟩)
      else Sum.inl (Sum.inl ⟨v.1 - (l + x), by omega⟩) := by rfl

/-- Coordinate equivalence regrouping `WireConfig l d × WireConfig l d` into
`StrippedConfig l d`. -/
def strippedWireEquiv (l d : ℕ) :
    (WireConfig l d × WireConfig l d) ≃ StrippedConfig l d where
  toFun := fun ⟨⟨L1, R1⟩, ⟨L2, R2⟩⟩ ↦ ((R1, L2), (finRevConfigEquiv d l L1, R2))
  invFun := fun ⟨⟨R1, L2⟩, ⟨L1rev, R2⟩⟩ ↦ ((finRevConfigEquiv d l L1rev, R1), (L2, R2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext (funext fun _ ↦ by simp) rfl) rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ by simp) rfl)

@[simp] theorem strippedWireEquiv_symm_apply (l d : ℕ)
    (R1 L2 L1rev R2 : Fin l → Fin d) :
    (strippedWireEquiv l d).symm ((R1, L2), (L1rev, R2)) =
      ((finRevConfigEquiv d l L1rev, R1), (L2, R2)) := by rfl

/-- Wire-coordinate equivalence separating the core block `(active × coreGap)` from the
full-arm and decoupled maximally mixed wires `(fullGap × decoupled)`. -/
def coreBlockEquiv (l x p d : ℕ) (hp : p ≤ x) :
    ((((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) ×
     (((Fin p → Fin d) × (Fin p → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d)))) ≃
      WireConfig (l + x + l) d :=
  (Equiv.prodCongr (sumProdEquiv (Fin l) (Fin (x - p)) (Fin l) (Fin (x - p)) (Fin d))
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _)).trans
      (sumProdEquiv (Fin p) (Fin l) (Fin p) (Fin l) (Fin d)))).trans
    (wireSplitEquiv (coreLeftIdxEquiv l x p hp) (coreRightIdxEquiv l x p hp))

@[simp] theorem coreBlockEquiv_apply (l x p d : ℕ) (hp : p ≤ x)
    (lL rR : Fin l → Fin d) (lC rC : Fin (x - p) → Fin d)
    (rF lF : Fin p → Fin d) (rL lR : Fin l → Fin d) :
    coreBlockEquiv l x p d hp (((lL, rR), (lC, rC)), ((rF, lF), (rL, lR))) =
      (fun u ↦ if h1 : u.1 < l then lL (Fin.rev ⟨u.1, h1⟩)
        else if h2 : u.1 < l + x - p then lC ⟨u.1 - l, by omega⟩
        else if h3 : u.1 < l + x then lF ⟨l + x - 1 - u.1, by omega⟩
        else lR ⟨u.1 - (l + x), by omega⟩,
       fun v ↦ if h1 : v.1 < l then rL ⟨v.1, h1⟩
        else if h2 : v.1 < l + p then rF ⟨v.1 - l, by omega⟩
        else if h3 : v.1 < l + x then rC ⟨v.1 - (l + p), by omega⟩
        else rR ⟨v.1 - (l + x), by omega⟩) := by
  refine Prod.ext (funext fun u ↦ ?_) (funext fun v ↦ ?_) <;>
    (simp only [coreBlockEquiv, wireSplitEquiv, coreLeftIdxEquiv, coreRightIdxEquiv,
      sumProdEquiv, sumFunEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.prodProdProdComm_apply, Equiv.prodComm_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Function.comp_apply, Prod.swap_prod_mk];
      split_ifs <;> rfl)

/-- Core wire-grid gate product factors as `V_AC ⊗ₖ 1` in `coreBlockEquiv` coordinates. -/
theorem wireProd_coreGateList_submatrix_coreBlock {d l x t : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    let p := min x (2 * t - l); let hp : p ≤ x := Nat.min_le_left _ _
    ∃ V_AC : Matrix (((Fin l → Fin d) × (Fin l → Fin d)) ×
        ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) _ ℂ,
      (wireProd U (l + x + l) (coreGateList l x t)).submatrix
          (coreBlockEquiv l x p d hp) (coreBlockEquiv l x p d hp) =
        V_AC ⊗ₖ 1 := by
  intro p hp
  obtain ⟨V_AC0, hV_AC0⟩ := wireProd_submatrix_wireSplitEquiv_inl (d := d) U
    (coreLeftIdxEquiv l x p hp) (coreRightIdxEquiv l x p hp) (coreGateList l x t) (fun uv huv ↦ by
      simp only [coreGateList_def, List.mem_filter, decide_eq_true_eq] at huv
      rcases huv.2 with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
      · exact ⟨by simp [h1], by
          simp only [coreRightIdxEquiv_symm_apply, show ¬ (uv.2.1 < l) by omega,
            show ¬ (uv.2.1 < l + p) by omega, ↓reduceDIte]; split_ifs <;> rfl⟩
      · exact ⟨by simp [show ¬ (uv.1.1 < l) by omega, show uv.1.1 < l + x - p from h1],
          by simp [show ¬ (uv.2.1 < l) by omega, show ¬ (uv.2.1 < l + p) by omega,
            show ¬ (uv.2.1 < l + x) by omega]⟩)
  let eAC_in := sumProdEquiv (Fin l) (Fin (x - p)) (Fin l) (Fin (x - p)) (Fin d)
  let eFD_in := (Equiv.prodCongr (Equiv.prodComm (Fin p → Fin d) (Fin p → Fin d))
      (Equiv.prodComm (Fin l → Fin d) (Fin l → Fin d))).trans
    (sumProdEquiv (Fin p) (Fin l) (Fin p) (Fin l) (Fin d))
  refine ⟨V_AC0.submatrix eAC_in eAC_in, ?_⟩
  have h1 : (wireProd U (l + x + l) (coreGateList l x t)).submatrix
        (coreBlockEquiv l x p d hp) (coreBlockEquiv l x p d hp) =
      ((wireProd U (l + x + l) (coreGateList l x t)).submatrix
        (wireSplitEquiv (coreLeftIdxEquiv l x p hp) (coreRightIdxEquiv l x p hp))
        (wireSplitEquiv (coreLeftIdxEquiv l x p hp) (coreRightIdxEquiv l x p hp))).submatrix
        (Equiv.prodCongr eAC_in eFD_in) (Equiv.prodCongr eAC_in eFD_in) := rfl
  rw [h1, hV_AC0]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eFD_in.injective.eq_iff]

/-- In `coreBlockEquiv` coordinates, the initial wire-grid state `wireCoreState` decouples into a
core block tensored with maximally mixed full-staircase ancillae and decoupled `A_L/A_R` wires. -/
theorem wireCoreState_submatrix_coreBlock {d l x t : ℕ}
    (hlx : l ≤ x) (ht1 : x < 2 * t) (ht2 : 2 * t < x + 2 * l) :
    let n := l + x + l; let r := 2 * t; let p := min x (2 * t - l)
    let hp : p ≤ x := Nat.min_le_left _ _
    ∃ ρ_AC : Matrix (((Fin l → Fin d) × (Fin l → Fin d)) ×
        ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) _ ℂ,
      (wireCoreState d n r (by omega)).submatrix
          (coreBlockEquiv l x p d hp) (coreBlockEquiv l x p d hp) =
        ρ_AC ⊗ₖ ((((d : ℝ) ^ (2 * p))⁻¹ •
            (1 : Matrix ((Fin p → Fin d) × (Fin p → Fin d)) _ ℂ)) ⊗ₖ
          (((d : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ))) := by
  intro n r p hp
  let eL := coreLeftIdxEquiv l x p hp; let eR := coreRightIdxEquiv l x p hp
  let getL : (((Fin l → Fin d) × (Fin l → Fin d)) ×
        ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) → Fin l ⊕ Fin (x - p) → Fin d :=
    fun ⟨⟨lL, _⟩, ⟨lC, _⟩⟩ ↦ Sum.elim lL lC
  let getR : (((Fin l → Fin d) × (Fin l → Fin d)) ×
        ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) → Fin l ⊕ Fin (x - p) → Fin d :=
    fun ⟨⟨_, rR⟩, ⟨_, rC⟩⟩ ↦ Sum.elim rR rC
  refine ⟨Matrix.of fun ac₁ ac₂ ↦
      (∏ s : Fin l ⊕ Fin (x - p),
        if (eR (Sum.inl s)).1 < r then if getR ac₁ s = getR ac₂ s then (d : ℂ)⁻¹ else 0 else 1) *
      (∏ s : Fin l ⊕ Fin (x - p),
        if n - r ≤ (eL (Sum.inl s)).1 then if getL ac₁ s = getL ac₂ s then (d : ℂ)⁻¹ else 0
        else 1) *
      (∏ u : Fin (n - r),
        let uL : Fin l ⊕ Fin (x - p) :=
          if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩) else Sum.inr ⟨u.1 - l, by omega⟩
        let uR : Fin l ⊕ Fin (x - p) :=
          if h : u.1 + r < l + x then Sum.inr ⟨u.1 + r - (l + p), by omega⟩
          else Sum.inl ⟨u.1 + r - (l + x), by omega⟩
        bellPairState d (getL ac₁ uL, getR ac₁ uR) (getL ac₂ uL, getR ac₂ uR)), ?_⟩
  ext ⟨ac₁, ⟨⟨rF1, lF1⟩, ⟨rL1, lR1⟩⟩⟩ ⟨ac₂, ⟨⟨rF2, lF2⟩, ⟨rL2, lR2⟩⟩⟩
  simp only [Matrix.submatrix_apply, wireCoreState_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul,
    Prod.mk.injEq]
  have hprod_id : ∀ {k : ℕ} (f g : Fin k → Fin d),
      (∏ i : Fin k, if f i = g i then (d : ℂ)⁻¹ else 0) =
        ((d : ℝ) ^ k)⁻¹ * if f = g then (1 : ℂ) else 0 := fun {k} f g ↦ by
    by_cases hfg : f = g
    · subst hfg; simp [Finset.prod_const]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hfg
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfg, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [← eR.prod_comp, ← eL.prod_comp]
  have hsplitR : ∀ f : (Fin l ⊕ Fin (x - p)) ⊕ (Fin p ⊕ Fin l) → ℂ,
      ∏ s, f s = (∏ s : Fin l ⊕ Fin (x - p), f (Sum.inl s)) *
        ((∏ c : Fin p, f (Sum.inr (Sum.inl c))) * (∏ i : Fin l, f (Sum.inr (Sum.inr i)))) :=
    fun f ↦ by rw [Fintype.prod_sum_type]; congr 1; exact Fintype.prod_sum_type _
  rw [hsplitR, hsplitR]
  have hL_inl : ∀ ac fd s, (coreBlockEquiv l x p d hp (ac, fd)).1 (eL (Sum.inl s)) = getL ac s :=
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ s ↦ by
      cases s <;> simp [coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eL, getL]
  have hR_inl : ∀ ac fd s, (coreBlockEquiv l x p d hp (ac, fd)).2 (eR (Sum.inl s)) = getR ac s :=
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ s ↦ by
      cases s <;> simp [coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eR, getR]
  have hL_inrL : ∀ ac rF lF rL lR c,
      (coreBlockEquiv l x p d hp (ac, ((rF, lF), (rL, lR)))).1 (eL (Sum.inr (Sum.inl c))) =
        lF c := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ _ _ _ _ ↦ by
    simp [coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eL]
  have hL_inrR : ∀ ac rF lF rL lR j,
      (coreBlockEquiv l x p d hp (ac, ((rF, lF), (rL, lR)))).1 (eL (Sum.inr (Sum.inr j))) =
        lR j := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ _ _ _ _ ↦ by
    simp [coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eL]
  have hR_inrL : ∀ ac rF lF rL lR c,
      (coreBlockEquiv l x p d hp (ac, ((rF, lF), (rL, lR)))).2 (eR (Sum.inr (Sum.inl c))) =
        rF c := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ _ _ _ _ ↦ by
    simp [coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eR]
  have hR_inrR : ∀ ac rF lF rL lR i,
      (coreBlockEquiv l x p d hp (ac, ((rF, lF), (rL, lR)))).2 (eR (Sum.inr (Sum.inr i))) =
        rL i := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ _ _ _ _ ↦ by
    simp [coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eR]
  have hc1 : ∀ c : Fin p, (eR (Sum.inr (Sum.inl c))).1 < r :=
    fun c ↦ by dsimp [eR, coreRightIdxEquiv]; omega
  have hc2 : ∀ i : Fin l, (eR (Sum.inr (Sum.inr i))).1 < r :=
    fun i ↦ by dsimp [eR, coreRightIdxEquiv]; omega
  have hc3 : ∀ c : Fin p, n - r ≤ (eL (Sum.inr (Sum.inl c))).1 :=
    fun c ↦ by dsimp [eL, coreLeftIdxEquiv]; have := c.2; omega
  have hc4 : ∀ j : Fin l, n - r ≤ (eL (Sum.inr (Sum.inr j))).1 :=
    fun j ↦ by dsimp [eL, coreLeftIdxEquiv]; omega
  have hB : ∀ u : Fin (n - r),
      bellPairState d
          ((coreBlockEquiv l x p d hp (ac₁, ((rF1, lF1), (rL1, lR1)))).1 ⟨u.1, by omega⟩,
           (coreBlockEquiv l x p d hp (ac₁, ((rF1, lF1), (rL1, lR1)))).2 ⟨u.1 + r, by omega⟩)
          ((coreBlockEquiv l x p d hp (ac₂, ((rF2, lF2), (rL2, lR2)))).1 ⟨u.1, by omega⟩,
           (coreBlockEquiv l x p d hp (ac₂, ((rF2, lF2), (rL2, lR2)))).2 ⟨u.1 + r, by omega⟩) =
      bellPairState d
        (getL ac₁ (if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩) else Sum.inr ⟨u.1 - l, by omega⟩),
         getR ac₁ (if h : u.1 + r < l + x then Sum.inr ⟨u.1 + r - (l + p), by omega⟩
           else Sum.inl ⟨u.1 + r - (l + x), by omega⟩))
        (getL ac₂ (if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩) else Sum.inr ⟨u.1 - l, by omega⟩),
         getR ac₂ (if h : u.1 + r < l + x then Sum.inr ⟨u.1 + r - (l + p), by omega⟩
           else Sum.inl ⟨u.1 + r - (l + x), by omega⟩)) := fun u ↦ by
    have huL : (⟨u.1, by omega⟩ : Fin n) = eL (Sum.inl (if h : u.1 < l then
        Sum.inl (Fin.rev ⟨u.1, h⟩) else Sum.inr ⟨u.1 - l, by omega⟩)) := by
      split_ifs with h <;> exact Fin.ext (by simp [eL, coreLeftIdxEquiv, Fin.rev]; omega)
    have huR : (⟨u.1 + r, by omega⟩ : Fin n) = eR (Sum.inl (if h : u.1 + r < l + x then
        Sum.inr ⟨u.1 + r - (l + p), by omega⟩ else Sum.inl ⟨u.1 + r - (l + x), by omega⟩)) := by
      split_ifs with h <;> exact Fin.ext (by simp [eR, coreRightIdxEquiv]; omega)
    rw [huL, huR, hL_inl, hL_inl, hR_inl, hR_inl]
  have hB_prod : (∏ u : Fin (n - r),
      bellPairState d
          ((coreBlockEquiv l x p d hp (ac₁, ((rF1, lF1), (rL1, lR1)))).1 ⟨u.1, by omega⟩,
           (coreBlockEquiv l x p d hp (ac₁, ((rF1, lF1), (rL1, lR1)))).2 ⟨u.1 + r, by omega⟩)
          ((coreBlockEquiv l x p d hp (ac₂, ((rF2, lF2), (rL2, lR2)))).1 ⟨u.1, by omega⟩,
           (coreBlockEquiv l x p d hp (ac₂, ((rF2, lF2), (rL2, lR2)))).2 ⟨u.1 + r, by omega⟩)) =
      ∏ u : Fin (n - r), bellPairState d
        (getL ac₁ (if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩) else Sum.inr ⟨u.1 - l, by omega⟩),
         getR ac₁ (if h : u.1 + r < l + x then Sum.inr ⟨u.1 + r - (l + p), by omega⟩
           else Sum.inl ⟨u.1 + r - (l + x), by omega⟩))
        (getL ac₂ (if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩) else Sum.inr ⟨u.1 - l, by omega⟩),
         getR ac₂ (if h : u.1 + r < l + x then Sum.inr ⟨u.1 + r - (l + p), by omega⟩
           else Sum.inl ⟨u.1 + r - (l + x), by omega⟩)) :=
    Finset.prod_congr rfl fun u _ ↦ hB u
  rw [hB_prod]
  simp only [hL_inl, hR_inl, hL_inrL, hL_inrR, hR_inrL, hR_inrR, hc1, hc2, hc3, hc4, ↓reduceIte,
    hprod_id]
  have h2k : ∀ k : ℕ, ((((d : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * ((((d : ℝ) ^ k)⁻¹ : ℝ) : ℂ) =
      ((((d : ℝ) ^ (2 * k))⁻¹ : ℝ) : ℂ) := fun k ↦ by
    rw [show 2 * k = k + k by omega, pow_add, mul_inv]; push_cast; rfl
  by_cases h1 : rF1 = rF2 <;> by_cases h2 : lF1 = lF2 <;>
    by_cases h3 : rL1 = rL2 <;> by_cases h4 : lR1 = lR2
  · simp only [h1, h2, h3, h4, and_self, ↓reduceIte, mul_one]
    have hsc : ∀ A B C : ℂ,
        A * ((((d : ℝ) ^ p)⁻¹ : ℝ) * (((d : ℝ) ^ l)⁻¹ : ℝ)) *
          (B * ((((d : ℝ) ^ p)⁻¹ : ℝ) * (((d : ℝ) ^ l)⁻¹ : ℝ))) * C =
        A * B * C * ((((d : ℝ) ^ (2 * p))⁻¹ : ℝ) * (((d : ℝ) ^ (2 * l))⁻¹ : ℝ)) := by
      intro A B C; rw [← h2k p, ← h2k l]; ring
    exact hsc _ _ _
  all_goals simp [h1, h2, h3, h4]

/-- Quadruple rearrangement swapping the `coreGap` and `fullGap` factors between
`coreBlockEquiv` and full-staircase coordinates. -/
def quadRearrEquiv (l x p d : ℕ) :
    ((((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin p → Fin d) × (Fin p → Fin d))) ×
     (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d)))) ≃
    ((((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d))) ×
     (((Fin p → Fin d) × (Fin p → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d)))) where
  toFun := fun ⟨⟨a, f⟩, ⟨c, d0⟩⟩ ↦ ((a, c), (f, d0))
  invFun := fun ⟨⟨a, c⟩, ⟨f, d0⟩⟩ ↦ ((a, f), (c, d0))
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem quadRearrEquiv_apply (l x p d : ℕ) (a d0 : (Fin l → Fin d) × (Fin l → Fin d))
    (f : (Fin p → Fin d) × (Fin p → Fin d)) (c : (Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) :
    quadRearrEquiv l x p d ((a, f), (c, d0)) = ((a, c), (f, d0)) := by rfl

/-- The full left and right staircase gate products equal `Uboth ⊗ₖ 1` in rearranged core-block
coordinates. -/
theorem wireProd_fullStaircases_submatrix_coreBlock {d l x t : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    let p := min x (2 * t - l); let hp : p ≤ x := Nat.min_le_left _ _
    let eSep := Equiv.prodProdProdComm (Fin l → Fin d) (Fin l → Fin d)
      (Fin p → Fin d) (Fin p → Fin d)
    let Uboth := (iterStaircase (leftStaircaseUnitary U l) p ⊗ₖ
      iterStaircase (leftStaircaseUnitary (swapGate d * U * swapGate d) l) p).submatrix eSep eSep
    (wireProd U (l + x + l) (leftFullGateList l x t) *
      wireProd U (l + x + l) (rightFullGateList l x t)).submatrix
        ((quadRearrEquiv l x p d).trans (coreBlockEquiv l x p d hp))
        ((quadRearrEquiv l x p d).trans (coreBlockEquiv l x p d hp)) =
      Uboth ⊗ₖ 1 := by
  classical
  intro p hp eSep Uboth
  let eL_AF : (Fin l ⊕ Fin p) ⊕ (Fin (x - p) ⊕ Fin l) ≃ Fin (l + x + l) :=
    (Equiv.mk (fun s ↦ match s with
        | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a) | Sum.inl (Sum.inr c) => Sum.inr (Sum.inl c)
        | Sum.inr (Sum.inl k) => Sum.inl (Sum.inr k) | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j))
      (fun s ↦ match s with
        | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a) | Sum.inl (Sum.inr k) => Sum.inr (Sum.inl k)
        | Sum.inr (Sum.inl c) => Sum.inl (Sum.inr c) | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j))
      (fun s ↦ by rcases s with (a | c) | (k | j) <;> rfl)
      (fun s ↦ by rcases s with (a | k) | (c | j) <;> rfl)).trans (coreLeftIdxEquiv l x p hp)
  let eR_AF : (Fin p ⊕ Fin l) ⊕ (Fin (x - p) ⊕ Fin l) ≃ Fin (l + x + l) :=
    (Equiv.mk (fun s ↦ match s with
        | Sum.inl (Sum.inl c) => Sum.inr (Sum.inl c) | Sum.inl (Sum.inr b) => Sum.inl (Sum.inl b)
        | Sum.inr (Sum.inl k) => Sum.inl (Sum.inr k) | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i))
      (fun s ↦ match s with
        | Sum.inl (Sum.inl b) => Sum.inl (Sum.inr b) | Sum.inl (Sum.inr k) => Sum.inr (Sum.inl k)
        | Sum.inr (Sum.inl c) => Sum.inl (Sum.inl c) | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i))
      (fun s ↦ by rcases s with (c | b) | (k | i) <;> rfl)
      (fun s ↦ by rcases s with (b | k) | (c | i) <;> rfl)).trans (coreRightIdxEquiv l x p hp)
  let eAF : (((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin p → Fin d) × (Fin p → Fin d))) ≃
      ((Fin l ⊕ Fin p → Fin d) × (Fin p ⊕ Fin l → Fin d)) :=
    eSep.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (sumProdEquiv (Fin l) (Fin p) (Fin p) (Fin l) (Fin d)))
  let eCD : (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) ×
        ((Fin l → Fin d) × (Fin l → Fin d))) ≃
      ((Fin (x - p) ⊕ Fin l → Fin d) × (Fin (x - p) ⊕ Fin l → Fin d)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (sumProdEquiv (Fin (x - p)) (Fin l) (Fin (x - p)) (Fin l) (Fin d))
  have he_eq : (quadRearrEquiv l x p d).trans (coreBlockEquiv l x p d hp) =
      (Equiv.prodCongr eAF eCD).trans (wireSplitEquiv eL_AF eR_AF) := by
    ext ⟨⟨⟨lL, rR⟩, ⟨rF, lF⟩⟩, ⟨⟨lC, rC⟩, ⟨rL, lR⟩⟩⟩ u
    · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, quadRearrEquiv_apply,
        coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eAF, eCD, eL_AF,
        Equiv.symm_trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodComm_apply,
        Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Function.comp_apply, Prod.swap_prod_mk]
      rcases (coreLeftIdxEquiv l x p hp).symm u with (a | k) | (c | j) <;> rfl
    · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, quadRearrEquiv_apply,
        coreBlockEquiv, wireSplitEquiv, sumProdEquiv, sumFunEquiv, eAF, eCD, eR_AF,
        Equiv.symm_trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodComm_apply,
        Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Function.comp_apply, Prod.swap_prod_mk]
      rcases (coreRightIdxEquiv l x p hp).symm u with (j | k) | (c | i) <;> rfl
  rw [he_eq]
  set eTot := (Equiv.prodCongr eAF eCD).trans (wireSplitEquiv eL_AF eR_AF)
  have hgateL : ∀ (c : Fin p) (u : Fin l),
      (wireGate U (l + x + l) ⟨u.1, by omega⟩ ⟨l + c.1, by omega⟩).submatrix eTot eTot =
        ((liftStaircaseAt (staircaseGate U l u.rev) c ⊗ₖ 1).submatrix eSep eSep) ⊗ₖ 1 :=
    fun c u ↦ by
    have hu : (⟨u.1, by omega⟩ : Fin (l + x + l)) = eL_AF (Sum.inl (Sum.inl u.rev)) :=
      Fin.ext (by simp [eL_AF, coreLeftIdxEquiv, Fin.rev]; omega)
    have hv : (⟨l + c.1, by omega⟩ : Fin (l + x + l)) = eR_AF (Sum.inl (Sum.inl c)) :=
      Fin.ext (by simp [eR_AF, coreRightIdxEquiv])
    rw [hu, hv, show eTot = (Equiv.prodCongr eAF eCD).trans (wireSplitEquiv eL_AF eR_AF) from rfl,
      Equiv.coe_trans (Equiv.prodCongr eAF eCD), ← Matrix.submatrix_submatrix,
      wireGate_submatrix_wireSplitEquiv_inl]
    ext ⟨af1, cd1⟩ ⟨af2, cd2⟩
    have h1 := congrArg (fun M ↦ M
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) (eSep af1))
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) (eSep af2)))
      (wireGateOn_submatrix_sum_inl (α₂ := Fin p) (β₂ := Fin l) U u.rev c)
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.trans_apply, eAF, eCD.injective.eq_iff,
      liftStaircaseAt_staircaseGate_eq_wireGateOn] at h1 ⊢
    rw [h1]; simp [Prod.swap_inj]
  have hgateR : ∀ (c : Fin p) (b : Fin l),
      (wireGate U (l + x + l) ⟨l + x - 1 - c.1, by omega⟩ ⟨l + x + b.1, by omega⟩).submatrix
          eTot eTot =
        ((1 ⊗ₖ liftStaircaseAt (staircaseGate (swapGate d * U * swapGate d) l b) c).submatrix
          eSep eSep) ⊗ₖ 1 := fun c b ↦ by
    have hu : (⟨l + x - 1 - c.1, by omega⟩ : Fin (l + x + l)) = eL_AF (Sum.inl (Sum.inr c)) :=
      Fin.ext (by simp [eL_AF, coreLeftIdxEquiv])
    have hv : (⟨l + x + b.1, by omega⟩ : Fin (l + x + l)) = eR_AF (Sum.inl (Sum.inr b)) :=
      Fin.ext (by simp [eR_AF, coreRightIdxEquiv])
    rw [hu, hv, show eTot = (Equiv.prodCongr eAF eCD).trans (wireSplitEquiv eL_AF eR_AF) from rfl,
      Equiv.coe_trans (Equiv.prodCongr eAF eCD), ← Matrix.submatrix_submatrix,
      wireGate_submatrix_wireSplitEquiv_inl]
    ext ⟨af1, cd1⟩ ⟨af2, cd2⟩
    have h1 := congrArg (fun M ↦ M
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) (eSep af1))
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) (eSep af2)))
      (wireGateOn_submatrix_sum_inr (α₁ := Fin l) (β₁ := Fin p) U c b)
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.trans_apply, eAF, eCD.injective.eq_iff,
      liftStaircaseAt_rightStaircaseGate_eq_wireGateOn] at h1 ⊢
    rw [h1]; simp only [Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.prodComm_apply]
    split_ifs <;> simp_all
  have hrev_list : (List.finRange l).reverse.map Fin.rev = List.finRange l :=
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
      simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1 hi2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange]; exact Fin.ext (by dsimp [Fin.rev]; omega)
  let I1 : Matrix ((Fin l → Fin d) × (Fin p → Fin d))
      ((Fin l → Fin d) × (Fin p → Fin d)) ℂ := 1
  let I2 : Matrix (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) ×
      ((Fin l → Fin d) × (Fin l → Fin d)))
      (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) ×
      ((Fin l → Fin d) × (Fin l → Fin d))) ℂ := 1
  have hprod_hom : ∀ {α ι : Type} [Fintype α] [DecidableEq α]
      (L : List ι) (g : ι → List (Fin (l + x + l) × Fin (l + x + l))) (f : ι → Matrix α α ℂ)
      (emb : Matrix α α ℂ →
        Matrix ((((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin p → Fin d) × (Fin p → Fin d))) ×
          (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d))))
          ((((Fin l → Fin d) × (Fin l → Fin d)) × ((Fin p → Fin d) × (Fin p → Fin d))) ×
          (((Fin (x - p) → Fin d) × (Fin (x - p) → Fin d)) × ((Fin l → Fin d) × (Fin l → Fin d))))
          ℂ),
      emb 1 = 1 → (∀ A B, emb (A * B) = emb A * emb B) →
      (∀ i ∈ L, (wireProd U (l + x + l) (g i)).submatrix eTot eTot = emb (f i)) →
      (wireProd U (l + x + l) (L.flatMap g)).submatrix eTot eTot = emb (L.map f).prod := by
    intro α ι _ _ L g f emb h1 hmul hstep
    induction L with
    | nil =>
      rw [List.flatMap_nil, wireProd_nil, List.map_nil, List.prod_nil, h1]
      ext; simp [Matrix.one_apply]
    | cons i L ih =>
      rw [List.flatMap_cons, wireProd_append, ← Matrix.submatrix_mul_equiv _ _ eTot eTot eTot,
        hstep i (List.mem_cons_self ..), ih fun j hj ↦ hstep j (List.mem_cons_of_mem i hj),
        List.map_cons, List.prod_cons, hmul]
  have hembL : ∀ A B : Matrix ((Fin l → Fin d) × (Fin p → Fin d)) _ ℂ,
      (((A * B) ⊗ₖ I1).submatrix eSep eSep) ⊗ₖ I2 =
      (((A ⊗ₖ I1).submatrix eSep eSep) ⊗ₖ I2) * (((B ⊗ₖ I1).submatrix eSep eSep) ⊗ₖ I2) :=
    fun A B ↦ by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.submatrix_mul_equiv (A ⊗ₖ I1) (B ⊗ₖ I1) eSep eSep eSep,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hembR : ∀ A B : Matrix ((Fin l → Fin d) × (Fin p → Fin d)) _ ℂ,
      ((I1 ⊗ₖ (A * B)).submatrix eSep eSep) ⊗ₖ I2 =
      (((I1 ⊗ₖ A).submatrix eSep eSep) ⊗ₖ I2) * (((I1 ⊗ₖ B).submatrix eSep eSep) ⊗ₖ I2) :=
    fun A B ↦ by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.submatrix_mul_equiv (I1 ⊗ₖ A) (I1 ⊗ₖ B) eSep eSep eSep,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hemb1 : ((I1 ⊗ₖ I1).submatrix eSep eSep) ⊗ₖ I2 = 1 := by
    change (((1 : Matrix ((Fin l → Fin d) × (Fin p → Fin d)) _ ℂ) ⊗ₖ 1).submatrix eSep eSep) ⊗ₖ
      (1 : Matrix _ _ ℂ) = 1
    rw [Matrix.one_kronecker_one]; ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have hfullL : (wireProd U (l + x + l) (leftFullGateList l x t)).submatrix eTot eTot =
      ((iterStaircase (leftStaircaseUnitary U l) p ⊗ₖ 1).submatrix eSep eSep) ⊗ₖ 1 := by
    refine hprod_hom (List.finRange p)
      (fun c ↦ (List.finRange l).reverse.map fun u ↦ (⟨u.1, by omega⟩, ⟨l + c.1, by omega⟩))
      (liftStaircaseAt (leftStaircaseUnitary U l))
      (fun M ↦ ((M ⊗ₖ 1).submatrix eSep eSep) ⊗ₖ 1) hemb1 hembL fun c _ ↦ ?_
    have hcol := hprod_hom (List.finRange l).reverse
      (fun u ↦ [(⟨u.1, by omega⟩, ⟨l + c.1, by omega⟩)]) (fun u ↦ staircaseGate U l u.rev)
      (fun M ↦ ((liftStaircaseAt M c ⊗ₖ 1).submatrix eSep eSep) ⊗ₖ 1)
      (by rw [liftStaircaseAt_one, hemb1]) (fun A B ↦ by rw [liftStaircaseAt_mul, hembL])
      (fun u _ ↦ by simpa using hgateL c u)
    have hfl : (List.finRange l).reverse.flatMap
          (fun u : Fin l ↦
            [((⟨u.1, by omega⟩ : Fin (l + x + l)), (⟨l + c.1, by omega⟩ : Fin (l + x + l)))]) =
        (List.finRange l).reverse.map fun u ↦ (⟨u.1, by omega⟩, ⟨l + c.1, by omega⟩) := by
      induction (List.finRange l).reverse <;> simp [*]
    have hmap : (List.finRange l).reverse.map (fun u ↦ staircaseGate U l u.rev) =
        (List.finRange l).map (staircaseGate U l) := by
      conv_rhs => rw [← hrev_list]
      rw [List.map_map]; rfl
    rw [← hfl, hcol, hmap, ← leftStaircaseUnitary_def]
  have hfullR : (wireProd U (l + x + l) (rightFullGateList l x t)).submatrix eTot eTot =
      ((1 ⊗ₖ iterStaircase (leftStaircaseUnitary (swapGate d * U * swapGate d) l) p).submatrix
        eSep eSep) ⊗ₖ 1 := by
    refine hprod_hom (List.finRange p)
      (fun c ↦ (List.finRange l).map fun b ↦ (⟨l + x - 1 - c.1, by omega⟩, ⟨l + x + b.1, by omega⟩))
      (liftStaircaseAt (leftStaircaseUnitary (swapGate d * U * swapGate d) l))
      (fun M ↦ ((1 ⊗ₖ M).submatrix eSep eSep) ⊗ₖ 1) hemb1 hembR fun c _ ↦ ?_
    have hrow := hprod_hom (List.finRange l)
      (fun b ↦ [(⟨l + x - 1 - c.1, by omega⟩, ⟨l + x + b.1, by omega⟩)])
      (staircaseGate (swapGate d * U * swapGate d) l)
      (fun M ↦ ((1 ⊗ₖ liftStaircaseAt M c).submatrix eSep eSep) ⊗ₖ 1)
      (by rw [liftStaircaseAt_one, hemb1]) (fun A B ↦ by rw [liftStaircaseAt_mul, hembR])
      (fun b _ ↦ by simpa using hgateR c b)
    have hfl : (List.finRange l).flatMap
          (fun b : Fin l ↦ [((⟨l + x - 1 - c.1, by omega⟩ : Fin (l + x + l)),
            (⟨l + x + b.1, by omega⟩ : Fin (l + x + l)))]) =
        (List.finRange l).map fun b ↦ (⟨l + x - 1 - c.1, by omega⟩, ⟨l + x + b.1, by omega⟩) := by
      induction (List.finRange l) <;> simp [*]
    rw [← hfl, hrow, ← leftStaircaseUnitary_def]
  rw [← Matrix.submatrix_mul_equiv _ _ eTot eTot eTot, hfullL, hfullR, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.submatrix_mul_equiv _ _ eSep eSep eSep, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

end Papers.arxiv_2408_16750
