module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.MultiwebSplit
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.Order.Hom.PowersetCard

/-!
# Loop-$k$ Multiweb Trace and Exterior-Power Monodromy (Eq. (15))

Formalizes Eqs. (14)–(15) (`main.tex:339–359`) of Sri Tata, *Rank-$N$ Dimer Models on Surfaces*
(`arXiv:2408.12066v1`):

1. **Spanning simple loop multiweb (`BipartiteLoop.loopMultiweb`)**: multiplicity `k` on forward
   edges and `N - k` on backward edges.
2. **Exterior-power monodromy identity (`blowupMultiwebTrace_loopMultiweb`)**: combining Jacobi's
   complementary minor identity with the Cauchy–Binet formula for `exteriorPower.map k` yields
   `tr(loop_k, Φ) = ± (∏ r, det(Φ(backwardEdge r))) * tr(⋀^k mon(loop))` over any `R`, and
   `± tr(⋀^k mon(loop))` when backward edges lie in `SL_N`.
3. **Bipartite cycle graph (`cycleRibbonGraph`)**: canonical `2n`-edge bipartite cycle witnessing
   non-vacuity of `BipartiteLoop.IsSpanningSimple`, together with the `GL_2(ℚ)` backward-edge
   counterexample (`blowupMultiwebTrace_loopMultiweb_ne_unit_mul_trace_of_non_slN`) showing why
   `hSL : ∀ r, (Φ (L.backwardEdge r)).1.det = 1` is necessary for Eq. (15).

## Main declarations

- `Papers.arxiv_2408_12066.BipartiteLoop.IsSpanningSimple`
- `Papers.arxiv_2408_12066.BipartiteLoop.loopMultiweb`
- `Papers.arxiv_2408_12066.blockSwapPerm`, `Papers.arxiv_2408_12066.BipartiteLoop.loopSign`
- `Papers.arxiv_2408_12066.blowupMultiwebTrace_loopMultiweb`
- `Papers.arxiv_2408_12066.blowupMultiwebTrace_loopMultiweb_slN`
- `Papers.arxiv_2408_12066.multiwebTrace_loopMultiweb_slN`
- `Papers.arxiv_2408_12066.cycleRibbonGraph`, `Papers.arxiv_2408_12066.cycleLoop`
- `Papers.arxiv_2408_12066.nonSL2BackwardConnection`,
  `Papers.arxiv_2408_12066.blowupMultiwebTrace_loopMultiweb_ne_unit_mul_trace_of_non_slN`,
  `Papers.arxiv_2408_12066.multiwebTrace_loopMultiweb_ne_unit_mul_trace_of_non_slN`
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Module TauCeti
open scoped BigOperators ExteriorAlgebra

universe u v

section LoopMultiwebMonodromy

variable {R : Type v} [CommRing R]

/-- Next cyclic index `(r + 1) mod n` in `Fin n`. -/
@[expose] def nextIdx (n : ℕ) (hn : 0 < n) (r : Fin n) : Fin n := ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Previous cyclic index `(r + n - 1) mod n` in `Fin n`. -/
def prevIdx (n : ℕ) (hn : 0 < n) (r : Fin n) : Fin n := ⟨(r.val + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma nextIdx_prevIdx (n : ℕ) (hn : 0 < n) (r : Fin n) :
    nextIdx n hn (prevIdx n hn r) = r := by
  ext; dsimp [nextIdx, prevIdx]
  by_cases h0 : r.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn zero_lt_one),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r.val - 1 < n), show r.val - 1 + 1 = r.val by omega,
      Nat.mod_eq_of_lt r.2]

private lemma prevIdx_nextIdx (n : ℕ) (hn : 0 < n) (r : Fin n) :
    prevIdx n hn (nextIdx n hn r) = r := by
  ext; dsimp [nextIdx, prevIdx]
  by_cases h1 : r.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1, show r.val + 1 + n - 1 = r.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt r.2]
  · rw [show r.val + 1 = n by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt hn zero_lt_one)]; omega

/-- Predicate that a `2n`-edge bipartite loop `L` visits every black and white vertex of `Γ`
once and has pairwise disjoint forward and backward edges. -/
structure BipartiteLoop.IsSpanningSimple {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (L : BipartiteLoop Γ n) : Prop where
  /-- Forward edges biject onto black vertices `b_1, …, b_n`. -/
  blackEnd_bijective : Function.Bijective (fun r : Fin n ↦ Γ.blackEnd (L.forwardEdge r))
  /-- Forward edges biject onto white vertices `w_1, …, w_n`. -/
  whiteEnd_bijective : Function.Bijective (fun r : Fin n ↦ Γ.whiteEnd (L.forwardEdge r))
  /-- Forward and backward edges are distinct. -/
  forward_ne_backward : ∀ r s : Fin n, L.forwardEdge r ≠ L.backwardEdge s

private lemma BipartiteLoop.IsSpanningSimple.forwardEdge_injective
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} {L : BipartiteLoop Γ n} (hL : L.IsSpanningSimple) :
    Function.Injective L.forwardEdge :=
  fun _ _ h ↦ hL.blackEnd_bijective.injective (congrArg Γ.blackEnd h)

private lemma BipartiteLoop.IsSpanningSimple.backwardEdge_injective
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} {L : BipartiteLoop Γ n} (hL : L.IsSpanningSimple) :
    Function.Injective L.backwardEdge := fun r₁ r₂ h ↦
  hL.whiteEnd_bijective.injective
    ((L.whiteEnd_eq r₁).trans ((congrArg Γ.whiteEnd h).trans (L.whiteEnd_eq r₂).symm))

private lemma loopMultiweb_sum_fiber {Γ : BipartiteRibbonGraph.{u}} {n N k : ℕ}
    (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) (hk : k ≤ N) {V : Type*} [DecidableEq V]
    (endOf : Γ.E → V) (ev : Fin n ≃ V) (hf : ∀ r, endOf (L.forwardEdge r) = ev r)
    (idx : Fin n ≃ Fin n) (hb : ∀ s, endOf (L.backwardEdge s) = ev (idx s)) (v : V) :
    let multFn (e : Γ.E) := by
      classical exact
        if ∃ r, L.forwardEdge r = e then k else if ∃ r, L.backwardEdge r = e then N - k else 0
    (∑ x : {e : Γ.E // endOf e = v}, multFn x.1) = N := by
  classical
  intro multFn
  let r₀ := ev.symm v; let s₀ := idx.symm r₀
  have h1 : endOf (L.forwardEdge r₀) = v := (hf r₀).trans (ev.apply_symm_apply v)
  have h2 : endOf (L.backwardEdge s₀) = v :=
    (hb s₀).trans (by rw [idx.apply_symm_apply, ev.apply_symm_apply])
  let x₁ : {e // endOf e = v} := ⟨L.forwardEdge r₀, h1⟩
  let x₂ : {e // endOf e = v} := ⟨L.backwardEdge s₀, h2⟩
  rw [← Finset.sum_subset (Finset.subset_univ ({x₁, x₂} : Finset _))]
  · rw [Finset.sum_pair (fun h ↦ hL.forward_ne_backward r₀ s₀ (congrArg Subtype.val h))]
    have hm1 : multFn (L.forwardEdge r₀) = k := by
      dsimp [multFn]; split_ifs with h <;> [rfl; exact absurd ⟨r₀, rfl⟩ h; exact absurd ⟨r₀, rfl⟩ h]
    have hm2 : multFn (L.backwardEdge s₀) = N - k := by
      dsimp [multFn]; split_ifs with ha hb'
      · obtain ⟨r, hr⟩ := ha; exact absurd hr (hL.forward_ne_backward r s₀)
      · rfl
      · exact absurd ⟨s₀, rfl⟩ hb'
    exact (congrArg₂ (· + ·) hm1 hm2).trans (Nat.add_sub_of_le hk)
  · intro x _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    dsimp [multFn]; split_ifs with ha hb'
    · obtain ⟨r, hr⟩ := ha
      have hrr : r = r₀ := ev.injective
        ((hf r).symm.trans ((congrArg endOf hr).trans (x.2.trans (h1.symm.trans (hf r₀)))))
      exact absurd (Subtype.ext (hr.symm.trans (congrArg L.forwardEdge hrr))) hnot.1
    · obtain ⟨s, hs⟩ := hb'
      have hss : s = s₀ := idx.injective (ev.injective
        ((hb s).symm.trans ((congrArg endOf hs).trans (x.2.trans (h2.symm.trans (hb s₀))))))
      exact absurd (Subtype.ext (hs.symm.trans (congrArg L.backwardEdge hss))) hnot.2
    · rfl

/-- The rank-`N` multiweb `loop_k` (`main.tex:339`) supported on a spanning simple loop `L`,
assigning multiplicity `k` to each forward edge `b_r → w_r`, `N - k` to each backward edge
`w_r → b_{r+1}`, and `0` elsewhere. -/
noncomputable def BipartiteLoop.loopMultiweb {Γ : BipartiteRibbonGraph.{u}}
    {n : ℕ} (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) {N k : ℕ} (hk : k ≤ N) :
    Multiweb Γ N where
  mult e := by
    classical
    exact if ∃ r, L.forwardEdge r = e then k else if ∃ r, L.backwardEdge r = e then N - k else 0
  sum_black := loopMultiweb_sum_fiber L hL hk Γ.blackEnd (Equiv.ofBijective _ hL.blackEnd_bijective)
    (fun _ ↦ rfl) ⟨nextIdx n L.pos, prevIdx n L.pos, prevIdx_nextIdx n L.pos,
      nextIdx_prevIdx n L.pos⟩ (fun s ↦ L.blackEnd_eq s)
  sum_white := loopMultiweb_sum_fiber L hL hk Γ.whiteEnd (Equiv.ofBijective _ hL.whiteEnd_bijective)
    (fun _ ↦ rfl) (Equiv.refl _) (fun s ↦ (L.whiteEnd_eq s).symm)

@[simp]
theorem BipartiteLoop.loopMultiweb_mult_forward {Γ : BipartiteRibbonGraph.{u}}
    {n : ℕ} (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) {N k : ℕ} (hk : k ≤ N)
    (r : Fin n) : (L.loopMultiweb hL hk).mult (L.forwardEdge r) = k := by
  classical
  change (if ∃ s, L.forwardEdge s = L.forwardEdge r then k else _) = k
  split_ifs with h1 <;> [rfl; exact absurd ⟨r, rfl⟩ h1; exact absurd ⟨r, rfl⟩ h1]

@[simp]
theorem BipartiteLoop.loopMultiweb_mult_backward {Γ : BipartiteRibbonGraph.{u}}
    {n : ℕ} (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) {N k : ℕ} (hk : k ≤ N)
    (r : Fin n) : (L.loopMultiweb hL hk).mult (L.backwardEdge r) = N - k := by
  classical
  change (if ∃ s, L.forwardEdge s = L.backwardEdge r then k
    else if ∃ s, L.backwardEdge s = L.backwardEdge r then N - k else 0) = N - k
  split_ifs with h1 h2
  · obtain ⟨s, hs⟩ := h1; exact absurd hs (hL.forward_ne_backward s r)
  · rfl
  · exact absurd ⟨r, rfl⟩ h2

theorem BipartiteLoop.loopMultiweb_mult_of_not_mem {Γ : BipartiteRibbonGraph.{u}}
    {n : ℕ} (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) {N k : ℕ} (hk : k ≤ N)
    {e : Γ.E} (hf : ∀ r, L.forwardEdge r ≠ e) (hb : ∀ r, L.backwardEdge r ≠ e) :
    (L.loopMultiweb hL hk).mult e = 0 := by
  classical
  change (if ∃ s, L.forwardEdge s = e then k
    else if ∃ s, L.backwardEdge s = e then N - k else 0) = 0
  split_ifs with h1 h2
  · obtain ⟨s, hs⟩ := h1; exact absurd hs (hf s)
  · obtain ⟨s, hs⟩ := h2; exact absurd hs (hb s)
  · rfl

/-- Block-swap permutation on `Fin N` exchanging the initial `k`-block with the trailing
`(N - k)`-block. -/
def blockSwapPerm (N k : ℕ) (hk : k ≤ N) : Equiv.Perm (Fin N) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))).symm.trans
    ((Equiv.sumComm (Fin k) (Fin (N - k))).trans
      (finSumFinEquiv.trans (finCongr ((Nat.add_comm (N - k) k).trans (Nat.add_sub_of_le hk)))))

/-- Definitional unfolding of `blockSwapPerm`. -/
theorem blockSwapPerm_def (N k : ℕ) (hk : k ≤ N) :
    blockSwapPerm N k hk =
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))).symm.trans
        ((Equiv.sumComm (Fin k) (Fin (N - k))).trans
          (finSumFinEquiv.trans
            (finCongr ((Nat.add_comm (N - k) k).trans (Nat.add_sub_of_le hk))))) := by rfl

/-- Canonical ciliation-dependent sign `±1 ∈ ℤˣ` relating the `loop_k` multiweb trace to
`tr(⋀^k mon(loop))` (Eq. (15), `main.tex:345`). -/
noncomputable def BipartiteLoop.loopSign {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (L : BipartiteLoop Γ n) (cil : Ciliation Γ) (N k : ℕ) (hk : k ≤ N) : ℤˣ :=
  (∏ r : Fin n,
      if (cil.blackPos (L.forwardEdge r)).val <
          (cil.blackPos (L.backwardEdge ⟨(r.val + n - 1) % n, Nat.mod_lt _ L.pos⟩)).val
      then 1 else Equiv.Perm.sign (blockSwapPerm N k hk)) *
    (∏ r : Fin n,
      if (cil.whitePos (L.forwardEdge r)).val < (cil.whitePos (L.backwardEdge r)).val
      then 1 else Equiv.Perm.sign (blockSwapPerm N k hk))

/-- Definitional unfolding of `BipartiteLoop.loopSign`. -/
theorem BipartiteLoop.loopSign_def {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (L : BipartiteLoop Γ n) (cil : Ciliation Γ) (N k : ℕ) (hk : k ≤ N) :
    L.loopSign cil N k hk =
      (∏ r : Fin n,
          if (cil.blackPos (L.forwardEdge r)).val <
              (cil.blackPos (L.backwardEdge ⟨(r.val + n - 1) % n, Nat.mod_lt _ L.pos⟩)).val
          then 1 else Equiv.Perm.sign (blockSwapPerm N k hk)) *
        (∏ r : Fin n,
          if (cil.whitePos (L.forwardEdge r)).val < (cil.whitePos (L.backwardEdge r)).val
          then 1 else Equiv.Perm.sign (blockSwapPerm N k hk)) := by rfl

private noncomputable def splitEquiv {N k : ℕ} (hk : k ≤ N) : Fin k ⊕ Fin (N - k) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private lemma pcard {α : Type*} {k : ℕ} (s : Set.powersetCard α k) : s.1.card = k := s.2

private lemma card_compl_powersetCard {N k : ℕ} (I : Set.powersetCard (Fin N) k) :
    I.1ᶜ.card = N - k := by rw [Finset.card_compl, Fintype.card_fin, pcard I]

private noncomputable def shufflePerm {N k : ℕ} (hk : k ≤ N) (I : Set.powersetCard (Fin N) k) :
    Equiv.Perm (Fin N) :=
  (splitEquiv hk).symm.trans (finSumEquivOfFinset (pcard I) (card_compl_powersetCard I))

private lemma eq_of_strictMono_perm {β : Type*} [LinearOrder β] {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {f : Fin n → β}
    (h₁ : StrictMono (f ∘ σ₁)) (h₂ : StrictMono (f ∘ σ₂)) : σ₁ = σ₂ := by
  have hiso : StrictMono.orderIsoOfSurjective (σ₂.symm ∘ σ₁)
      (fun _ _ hr ↦ h₂.lt_iff_lt.mp (by simpa [Function.comp_apply] using h₁ hr))
      (σ₂.symm.surjective.comp σ₁.surjective) = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  exact Equiv.ext fun r ↦ σ₂.symm.injective
    ((congrArg (fun g : Fin n ≃o Fin n ↦ g r) hiso).trans (σ₂.symm_apply_apply r).symm)

private lemma blowupMatching_eq_of_subset {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M₁ M₂ : BlowupMatching Γ N} (h : M₁.edges ⊆ M₂.edges) : M₁ = M₂ := by
  have hc : ∀ M : BlowupMatching Γ N, M.edges.card = Fintype.card (Γ.B × Fin N) := fun M ↦ by
    rw [← Fintype.card_coe]; exact Fintype.card_congr M.blackEquivEdges.symm
  exact BlowupMatching.ext (Finset.eq_of_subset_of_card_le h (by rw [hc M₁, hc M₂]))

private lemma mem_blackIndicesAbove_iff {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M : BlowupMatching Γ N} {e : Γ.E} {i : Fin N} :
    i ∈ M.blackIndicesAbove e ↔ ∃ p ∈ M.edgePairs e, p.1 = i := by
  rw [M.blackIndicesAbove_def, Finset.mem_image]

private lemma mem_whiteIndicesAbove_iff {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M : BlowupMatching Γ N} {e : Γ.E} {j : Fin N} :
    j ∈ M.whiteIndicesAbove e ↔ ∃ p ∈ M.edgePairs e, p.2 = j := by
  rw [M.whiteIndicesAbove_def, Finset.mem_image]

private lemma mem_edgePairs_indicesAboveEquiv {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (idx : M.blackIndicesAbove e) :
    (idx.1, (M.indicesAboveEquiv e idx).1) ∈ M.edgePairs e := by
  obtain ⟨⟨i, j⟩, hij, hi⟩ := mem_blackIndicesAbove_iff.mp idx.2
  dsimp only at hi; subst hi
  have hb := M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij)
    (rfl : Γ.blackEnd (e, idx.1, j).1 = Γ.blackEnd e) rfl
  rw [BlowupMatching.coe_indicesAboveEquiv_apply,
    show (M.blackEdge (Γ.blackEnd e) idx.1).2.2 = j from congrArg (fun z ↦ z.2.2) hb.symm]
  exact hij

/-- Submatrix minor identity relating `(M.submatrix I J).det` to the matrix of
`exteriorPower.map k M.mulVecLin` in the standard exterior-power basis. -/
theorem det_submatrix_eq_toMatrix_exteriorPower {N k : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (I J : Set.powersetCard (Fin N) k) :
    (M.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det =
      LinearMap.toMatrix ((Pi.basisFun R (Fin N)).exteriorPower k)
        ((Pi.basisFun R (Fin N)).exteriorPower k) (exteriorPower.map k M.mulVecLin) I J := by
  rw [Module.Basis.toMatrix_exteriorPower_map, ← Matrix.det_transpose]
  congr 1; ext a b; simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]

private lemma list_prod_matrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) (A : Fin (m + 1) → Matrix ι ι R) (i₀ i₁ : ι),
      (List.ofFn A).prod i₀ i₁ = ∑ f : Fin m → ι,
        ∏ r : Fin (m + 1), A r (if h0 : r.val = 0 then i₀ else f ⟨r.val - 1, by omega⟩)
          (if hr : r.val < m then f ⟨r.val, hr⟩ else i₁)
  | 0, A, i₀, i₁ => by
    have hL : (List.ofFn A).prod = A 0 := by simp [List.ofFn_succ]
    rw [hL, Fintype.sum_unique, Fin.prod_univ_one]; rfl
  | m + 1, A, i₀, i₁ => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_prod_matrix_apply m (fun r ↦ A r.succ), Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨j, x⟩
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg (A 0 i₀ j * ·) (Finset.prod_congr rfl fun (r : Fin (m + 1)) _ ↦ ?_)
    have h1 : (if h0 : r.succ.val = 0 then i₀
        else Fin.cons (α := fun _ : Fin (m + 1) ↦ ι) j x ⟨r.succ.val - 1, by simp; omega⟩) =
        (if h0 : r.val = 0 then j else x ⟨r.val - 1, by omega⟩) := by
      split_ifs with ha
      · simp at ha
      · simp at ha
      · have hz : (⟨r.succ.val - 1, by simp; omega⟩ : Fin (m + 1)) = 0 := by
          ext; simp only [Fin.val_succ, Fin.val_zero]; omega
        rw [hz]; rfl
      · have hs : (⟨r.succ.val - 1, by simp; omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨r.val - 1, by omega⟩ := by ext; simp only [Fin.val_succ]; omega
        rw [hs, Fin.cons_succ]
    have h2 : (if hr : r.succ.val < m + 1 then
        Fin.cons (α := fun _ : Fin (m + 1) ↦ ι) j x ⟨r.succ.val, hr⟩ else i₁) =
        (if hr : r.val < m then x ⟨r.val, hr⟩ else i₁) := by
      split_ifs with ha hb
      · have hs : (⟨r.succ.val, ha⟩ : Fin (m + 1)) = Fin.succ ⟨r.val, hb⟩ := Fin.ext (by simp)
        rw [hs, Fin.cons_succ]
      · simp at ha; omega
      · simp at ha; omega
      · rfl
    exact congrArg₂ (A r.succ) h1.symm h2.symm

private lemma list_units_val_prod {N : ℕ} :
    ∀ l : List (Matrix.GeneralLinearGroup (Fin N) R), l.prod.1 = (l.map Units.val).prod
  | [] => rfl
  | _ :: xs => by
    rw [List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, list_units_val_prod xs]

private lemma list_toMatrix_extPower_prod {N k : ℕ} :
    ∀ l : List (Matrix (Fin N) (Fin N) R),
      LinearMap.toMatrix ((Pi.basisFun R (Fin N)).exteriorPower k)
          ((Pi.basisFun R (Fin N)).exteriorPower k) (exteriorPower.map k l.prod.mulVecLin) =
        (l.map fun M ↦ LinearMap.toMatrix ((Pi.basisFun R (Fin N)).exteriorPower k)
          ((Pi.basisFun R (Fin N)).exteriorPower k) (exteriorPower.map k M.mulVecLin)).prod
  | [] => by
    classical
    rw [List.prod_nil, List.map_nil, List.prod_nil, Matrix.mulVecLin_one,
      exteriorPower.map_id, LinearMap.toMatrix_id]
  | _ :: xs => by
    classical
    let b := (Pi.basisFun R (Fin N)).exteriorPower k
    rw [List.prod_cons, List.map_cons, List.prod_cons, Matrix.mulVecLin_mul,
      exteriorPower.map_comp, LinearMap.toMatrix_comp b b b, list_toMatrix_extPower_prod xs]

private lemma trace_exteriorPower_monodromy {Γ : BipartiteRibbonGraph.{u}} {n N k : ℕ}
    (Φ : GLConnection Γ N R) (L : BipartiteLoop Γ n) :
    LinearMap.trace R (⋀[R]^k (EdgeSpace N R))
        (exteriorPower.map k (Φ.monodromyMatrix L).mulVecLin) =
      ∑ I : Fin n → Set.powersetCard (Fin N) k, ∑ J : Fin n → Set.powersetCard (Fin N) k,
        ∏ r : Fin n, ((Φ (L.forwardEdge r)).1.submatrix ((I r).1.orderEmbOfFin (pcard (I r)))
          ((J r).1.orderEmbOfFin (pcard (J r)))).det *
        (((Φ (L.backwardEdge r))⁻¹.1).submatrix ((J r).1.orderEmbOfFin (pcard (J r)))
          ((I (nextIdx n L.pos r)).1.orderEmbOfFin (pcard (I (nextIdx n L.pos r))))).det := by
  classical
  let b := (Pi.basisFun R (Fin N)).exteriorPower k
  let stepM (r : Fin n) := (Φ (L.forwardEdge r) * (Φ (L.backwardEdge r))⁻¹).1
  have hmon : LinearMap.toMatrix b b (exteriorPower.map k (Φ.monodromyMatrix L).mulVecLin) =
      (List.ofFn fun r ↦
        LinearMap.toMatrix b b (exteriorPower.map k (stepM r).mulVecLin)).prod := by
    rw [GLConnection.monodromyMatrix_def, GLConnection.monodromy_def, list_units_val_prod,
      List.map_ofFn, list_toMatrix_extPower_prod, List.map_ofFn]; rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero L.pos.ne'
  rw [LinearMap.trace_eq_matrix_trace R b, hmon, Matrix.trace]
  simp_rw [Matrix.diag_apply, list_prod_matrix_apply m]
  rw [← Fintype.sum_prod_type',
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Set.powersetCard (Fin N) k))]
  refine Finset.sum_congr rfl fun ⟨i₀, tail⟩ _ ↦ ?_
  let I : Fin (m + 1) → Set.powersetCard (Fin N) k := Fin.cons i₀ tail
  have hstep : ∀ (r : Fin (m + 1)) (I₀ I₁ : Set.powersetCard (Fin N) k),
      LinearMap.toMatrix b b (exteriorPower.map k (stepM r).mulVecLin) I₀ I₁ =
        ∑ Jr : Set.powersetCard (Fin N) k,
          ((Φ (L.forwardEdge r)).1.submatrix (I₀.1.orderEmbOfFin (pcard I₀))
            (Jr.1.orderEmbOfFin (pcard Jr))).det *
          (((Φ (L.backwardEdge r))⁻¹.1).submatrix (Jr.1.orderEmbOfFin (pcard Jr))
            (I₁.1.orderEmbOfFin (pcard I₁))).det := fun r I₀ I₁ ↦ by
    dsimp [stepM]; rw [Matrix.mulVecLin_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp b b b,
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← det_submatrix_eq_toMatrix_exteriorPower, ← det_submatrix_eq_toMatrix_exteriorPower]
  have hI_l : ∀ r : Fin (m + 1),
      (if h0 : r.val = 0 then i₀ else tail ⟨r.val - 1, by omega⟩) = I r := fun r ↦ by
    split_ifs with h0
    · exact (congrArg I (Fin.ext h0 : r = 0)).symm
    · exact ((congrArg I
        (Fin.ext (by simp; omega) : r = Fin.succ ⟨r.val - 1, by omega⟩)).trans
        (@Fin.cons_succ m (fun _ ↦ Set.powersetCard (Fin N) k) i₀ tail
          ⟨r.val - 1, by omega⟩)).symm
  have hI_r : ∀ r : Fin (m + 1), (if hr : r.val < m then tail ⟨r.val, hr⟩ else i₀) =
      I (nextIdx (m + 1) L.pos r) := fun r ↦ by
    split_ifs with hr
    · rw [show nextIdx (m + 1) L.pos r = Fin.succ ⟨r.val, hr⟩ from
        Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hr))]; rfl
    · rw [show nextIdx (m + 1) L.pos r = 0 from
        Fin.ext (by dsimp [nextIdx]; rw [show r.val + 1 = m + 1 by omega, Nat.mod_self])]; rfl
  simp_rw [hI_l, hI_r, hstep, Fintype.prod_sum]; rfl

private lemma twoBlock_strictMono {a b N d : ℕ} (hab : a + b = N) (slot : Fin N → Fin d)
    (p₁ p₂ : Fin d) (hp : p₁ < p₂) (e₁ : Fin a ↪o Fin N) (e₂ : Fin b ↪o Fin N)
    (hs₁ : ∀ x, slot (e₁ x) = p₁) (hs₂ : ∀ y, slot (e₂ y) = p₂)
    (g : Fin a ⊕ Fin b ≃ Fin N) (hg₁ : ∀ x, g (Sum.inl x) = e₁ x)
    (hg₂ : ∀ y, g (Sum.inr y) = e₂ y) :
    StrictMono fun s : Fin N ↦
      let u := g ((finSumFinEquiv.trans (finCongr hab)).symm s)
      toLex (slot u, u) := by
  let sp := finSumFinEquiv.trans (finCongr hab)
  intro s₁ s₂ hs
  change toLex (slot (g (sp.symm s₁)), g (sp.symm s₁)) <
    toLex (slot (g (sp.symm s₂)), g (sp.symm s₂))
  rcases hx : sp.symm s₁ with x₁ | y₁ <;> rcases hy : sp.symm s₂ with x₂ | y₂
  · rw [hg₁, hg₁, hs₁, hs₁]
    have hs' : x₁ < x₂ := Fin.lt_def.mpr (by
      rw [(Equiv.symm_apply_eq _).mp hx, (Equiv.symm_apply_eq _).mp hy] at hs
      simpa [sp] using Fin.lt_def.mp hs)
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, e₁.strictMono hs'⟩)
  · rw [hg₁, hg₂, hs₁, hs₂]; exact Prod.Lex.lt_iff.mpr (Or.inl hp)
  · rw [(Equiv.symm_apply_eq _).mp hx, (Equiv.symm_apply_eq _).mp hy] at hs
    have hv := Fin.lt_def.mp hs; dsimp [sp] at hv; have := x₂.2; omega
  · rw [hg₂, hg₂, hs₂, hs₂]
    have hs' : y₁ < y₂ := Fin.lt_def.mpr (by
      rw [(Equiv.symm_apply_eq _).mp hx, (Equiv.symm_apply_eq _).mp hy] at hs
      have hv := Fin.lt_def.mp hs; dsimp [sp] at hv; omega)
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, e₂.strictMono hs'⟩)

private lemma twoEdgeLexPerm_eq {N k d : ℕ} (hk : k ≤ N) (I : Set.powersetCard (Fin N) k)
    (slot : Fin N → Fin d) (p₁ p₂ : Fin d) (hp : p₁.val ≠ p₂.val)
    (hs₁ : ∀ a : Fin k, slot (I.1.orderEmbOfFin (pcard I) a) = p₁)
    (hs₂ : ∀ c : Fin (N - k), slot (I.1ᶜ.orderEmbOfFin (card_compl_powersetCard I) c) = p₂)
    (σ : Equiv.Perm (Fin N)) (hσ : StrictMono fun r : Fin N ↦ toLex (slot (σ r), σ r)) :
    σ = if p₁.val < p₂.val then shufflePerm hk I
      else shufflePerm hk I * (blockSwapPerm N k hk)⁻¹ := by
  let sw := finSumEquivOfFinset (pcard I) (card_compl_powersetCard I)
  split_ifs with hlt
  · exact eq_of_strictMono_perm (f := fun i ↦ toLex (slot i, i)) hσ <|
      twoBlock_strictMono (Nat.add_sub_of_le hk) slot p₁ p₂ (Fin.lt_def.mpr hlt) _ _ hs₁ hs₂ sw
        (fun _ ↦ finSumEquivOfFinset_inl (pcard I) (card_compl_powersetCard I) _)
        (fun _ ↦ finSumEquivOfFinset_inr (pcard I) (card_compl_powersetCard I) _)
  · have hgt : p₂ < p₁ := Fin.lt_def.mpr (lt_of_le_of_ne (Nat.not_lt.mp hlt) hp.symm)
    have hprod : shufflePerm hk I * (blockSwapPerm N k hk)⁻¹ =
        (finSumFinEquiv.trans (finCongr ((Nat.add_comm (N - k) k).trans
          (Nat.add_sub_of_le hk)))).symm.trans
          ((Equiv.sumComm (Fin (N - k)) (Fin k)).trans sw) := Equiv.ext fun s ↦ by
      change sw ((splitEquiv hk).symm ((blockSwapPerm N k hk).symm s)) = _
      dsimp [blockSwapPerm, splitEquiv]; simp
    rw [hprod]
    exact eq_of_strictMono_perm (f := fun i ↦ toLex (slot i, i)) hσ <|
      twoBlock_strictMono ((Nat.add_comm (N - k) k).trans (Nat.add_sub_of_le hk)) slot p₂ p₁ hgt
        _ _ hs₂ hs₁ ((Equiv.sumComm (Fin (N - k)) (Fin k)).trans sw)
        (fun _ ↦ finSumEquivOfFinset_inr (pcard I) (card_compl_powersetCard I) _)
        (fun _ ↦ finSumEquivOfFinset_inl (pcard I) (card_compl_powersetCard I) _)

private lemma sigmaVertexPerm_loopMultiweb {V : Type*} {d : ℕ} {N k : ℕ} (hk : k ≤ N)
    {E : Type*} (endOf : E → V) (v : V) (ordV : Fin d ≃ {e : E // endOf e = v})
    (eFwd eBack : E) (hF : endOf eFwd = v) (hB : endOf eBack = v) (hne : eFwd ≠ eBack)
    (idxSet : E → Finset (Fin N)) (slot : Fin N → Fin d)
    (hslot : ∀ (e : E) (he : endOf e = v) (i : Fin N), i ∈ idxSet e → slot i = ordV.symm ⟨e, he⟩)
    (I : Set.powersetCard (Fin N) k) (hI : idxSet eFwd = I.1) (hC : idxSet eBack = I.1ᶜ)
    (σ : Equiv.Perm (Fin N)) (hσ : StrictMono fun r ↦ toLex (slot (σ r), σ r)) :
    Equiv.Perm.sign σ = Equiv.Perm.sign (shufflePerm hk I) *
      if (ordV.symm ⟨eFwd, hF⟩).val < (ordV.symm ⟨eBack, hB⟩).val
      then 1 else Equiv.Perm.sign (blockSwapPerm N k hk) := by
  have hp : (ordV.symm ⟨eFwd, hF⟩).val ≠ (ordV.symm ⟨eBack, hB⟩).val := fun hv ↦
    hne (congrArg Subtype.val (ordV.symm.injective (Fin.ext hv)))
  rw [twoEdgeLexPerm_eq hk I slot _ _ hp
    (fun a ↦ hslot eFwd hF _ (by rw [hI]; exact Finset.orderEmbOfFin_mem _ _ a))
    (fun c ↦ hslot eBack hB _ (by rw [hC]; exact Finset.orderEmbOfFin_mem _ _ c)) σ hσ]
  split_ifs <;> simp [Equiv.Perm.sign_mul]

private lemma orderIso_cast_eq_orderEmbOfFin {α : Type*} [LinearOrder α] {s t : Finset α}
    {m d : ℕ} (hs : s.card = m) (ht : t.card = d) (hst : s = t) (hm : m = d) (u : Fin d) :
    ((s.orderIsoOfFin hs) (u.cast hm.symm)).1 = t.orderEmbOfFin ht u := by
  subst hst; subst hm; rfl

private lemma sigmaEdgePerm_of_edgePairs {Γ : BipartiteRibbonGraph.{u}} {N d : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (hm : M.multiplicity e = d)
    {sB sW : Finset (Fin N)} (hsB : sB.card = d) (hsW : sW.card = d) (τ : Equiv.Perm (Fin d))
    (hpairs : M.edgePairs e = Finset.univ.image fun u : Fin d ↦
      (sB.orderEmbOfFin hsB u, sW.orderEmbOfFin hsW (τ u))) :
    M.blackIndicesAbove e = sB ∧ M.whiteIndicesAbove e = sW ∧
      M.sigmaEdgePerm e = (finCongr hm.symm).permCongr τ := by
  have hbSet : M.blackIndicesAbove e = sB := Finset.eq_of_subset_of_card_le
    (fun i hi ↦ by
      obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp (M.blackIndicesAbove_def e ▸ hi)
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hpairs ▸ hp); exact Finset.orderEmbOfFin_mem _ _ u)
    (by rw [M.card_blackIndicesAbove, hm, hsB])
  have hwSet : M.whiteIndicesAbove e = sW := Finset.eq_of_subset_of_card_le
    (fun j hj ↦ by
      obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp (M.whiteIndicesAbove_def e ▸ hj)
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hpairs ▸ hp)
      exact Finset.orderEmbOfFin_mem _ _ (τ u))
    (by rw [M.card_whiteIndicesAbove, hm, hsW])
  refine ⟨hbSet, hwSet, Equiv.ext fun t ↦ ?_⟩
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  let isoW := (M.whiteIndicesAbove e).orderIsoOfFin (M.card_whiteIndicesAbove e)
  let u := t.cast hm
  rw [M.sigmaEdgePerm_def]; change isoW.symm (M.indicesAboveEquiv e (isoB t)) = (τ u).cast hm.symm
  apply isoW.injective; rw [isoW.apply_symm_apply]; apply Subtype.ext
  rw [M.coe_indicesAboveEquiv_apply,
    orderIso_cast_eq_orderEmbOfFin (M.card_whiteIndicesAbove e) hsW hwSet hm (τ u),
    show t = u.cast hm.symm by simp [u]]
  have hmp : ((isoB (u.cast hm.symm)).1, sW.orderEmbOfFin hsW (τ u)) ∈ M.edgePairs e := by
    rw [orderIso_cast_eq_orderEmbOfFin (M.card_blackIndicesAbove e) hsB hbSet hm u, hpairs]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  exact congrArg (fun z ↦ z.2.2)
    (M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hmp) rfl rfl).symm

private lemma existsUnique_two_blocks {E V : Type*} [DecidableEq E] {n N k : ℕ}
    (ev : Fin n ≃ V) (fE bE : Fin n → E) (idx : Fin n ≃ Fin n)
    (endOf : E → V) (proj : E × Fin N × Fin N → Fin N)
    (hfE : ∀ r, endOf (fE r) = ev r) (hbE : ∀ s, endOf (bE s) = ev (idx s))
    (K : Fin n → Set.powersetCard (Fin N) k)
    (fEdge : Fin n → Fin k → E × Fin N × Fin N) (bEdge : Fin n → Fin (N - k) → E × Fin N × Fin N)
    (hf_fst : ∀ r a, (fEdge r a).1 = fE r) (hb_fst : ∀ s c, (bEdge s c).1 = bE s)
    (hf_in : ∀ r u, u ∈ (K r).1 → ∃ a, proj (fEdge r a) = u)
    (hb_in : ∀ s u, u ∈ (K (idx s)).1ᶜ → ∃ c, proj (bEdge s c) = u)
    (hf_mem : ∀ r a, proj (fEdge r a) ∈ (K r).1) (hb_mem : ∀ s c, proj (bEdge s c) ∈ (K (idx s)).1ᶜ)
    (hf_inj : ∀ r a₁ a₂, proj (fEdge r a₁) = proj (fEdge r a₂) → a₁ = a₂)
    (hb_inj : ∀ s c₁ c₂, proj (bEdge s c₁) = proj (bEdge s c₂) → c₁ = c₂) (v : V) (i : Fin N) :
    ∃! x, x ∈ (Finset.univ.biUnion fun r ↦ Finset.univ.image (fEdge r)) ∪
        (Finset.univ.biUnion fun s ↦ Finset.univ.image (bEdge s)) ∧ endOf x.1 = v ∧ proj x = i := by
  let r := ev.symm v; have hvr : ev r = v := ev.apply_symm_apply v
  by_cases hi : i ∈ (K r).1
  · obtain ⟨a, ha⟩ := hf_in r i hi
    refine ⟨fEdge r a, ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩),
      (congrArg endOf (hf_fst r a)).trans ((hfE r).trans hvr), ha⟩, ?_⟩
    rintro x ⟨hx, hvx, hix⟩; rcases Finset.mem_union.mp hx with hxf | hxb
    · obtain ⟨s, -, hxs⟩ := Finset.mem_biUnion.mp hxf
      obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hxs
      have hsr : s = r := ev.injective ((hfE s).symm.trans
        ((congrArg endOf (hf_fst s a')).symm.trans (hvx.trans hvr.symm)))
      subst hsr; exact congrArg (fEdge r) (hf_inj r a' a (hix.trans ha.symm))
    · obtain ⟨s, -, hxs⟩ := Finset.mem_biUnion.mp hxb
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hxs
      have hsr : idx s = r := ev.injective ((hbE s).symm.trans
        ((congrArg endOf (hb_fst s c')).symm.trans (hvx.trans hvr.symm)))
      exact absurd hi (Finset.mem_compl.mp (hsr ▸ hix ▸ hb_mem s c'))
  · let s := idx.symm r; have hbs : idx s = r := idx.apply_symm_apply r
    obtain ⟨c, hc⟩ := hb_in s i (hbs.symm ▸ Finset.mem_compl.mpr hi)
    refine ⟨bEdge s c, ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩),
      (congrArg endOf (hb_fst s c)).trans ((hbE s).trans (hbs.symm ▸ hvr)), hc⟩, ?_⟩
    rintro x ⟨hx, hvx, hix⟩; rcases Finset.mem_union.mp hx with hxf | hxb
    · obtain ⟨r', -, hxr⟩ := Finset.mem_biUnion.mp hxf
      obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hxr
      have hr' : r' = r := ev.injective ((hfE r').symm.trans
        ((congrArg endOf (hf_fst r' a')).symm.trans (hvx.trans hvr.symm)))
      exact absurd (hr' ▸ hix ▸ hf_mem r' a') hi
    · obtain ⟨s', -, hxs⟩ := Finset.mem_biUnion.mp hxb
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hxs
      have hs' : s' = s := idx.injective ((ev.injective ((hbE s').symm.trans
        ((congrArg endOf (hb_fst s' c')).symm.trans (hvx.trans hvr.symm)))).trans hbs.symm)
      subst hs'; exact congrArg (bEdge s) (hb_inj s c' c (hix.trans hc.symm))

/-- **Loop-$k$ multiweb trace equals exterior-power monodromy trace** (Eq. (15),
`main.tex:345`) for any `GL_N` connection along a spanning simple bipartite loop `L`. -/
theorem blowupMultiwebTrace_loopMultiweb {Γ : BipartiteRibbonGraph.{u}}
    {n N k : ℕ} (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) (hk : k ≤ N)
    (cil : Ciliation Γ) (Φ : GLConnection Γ N R) :
    blowupMultiwebTrace (L.loopMultiweb hL hk) cil Φ.toGraphConnection =
      (L.loopSign cil N k hk : R) * (∏ r : Fin n, (Φ (L.backwardEdge r)).1.det) *
        LinearMap.trace R (⋀[R]^k (EdgeSpace N R))
          (exteriorPower.map k (Φ.monodromyMatrix L).mulVecLin) := by
  classical
  let m := L.loopMultiweb hL hk
  let eb := Equiv.ofBijective _ hL.blackEnd_bijective
  let ew := Equiv.ofBijective _ hL.whiteEnd_bijective
  let nextE : Fin n ≃ Fin n :=
    ⟨nextIdx n L.pos, prevIdx n L.pos, prevIdx_nextIdx n L.pos, nextIdx_prevIdx n L.pos⟩
  let Param := (Fin n → Set.powersetCard (Fin N) k) × (Fin n → Set.powersetCard (Fin N) k) ×
    (Fin n → Equiv.Perm (Fin k)) × (Fin n → Equiv.Perm (Fin (N - k)))
  let buildM (p : Param) : BlowupMatching Γ N :=
    let fwdEdge r a : BlowupEdge Γ N :=
      (L.forwardEdge r, (p.1 r).1.orderEmbOfFin (pcard (p.1 r)) a,
        (p.2.1 r).1.orderEmbOfFin (pcard (p.2.1 r)) (p.2.2.1 r a))
    let backEdge r c : BlowupEdge Γ N :=
      (L.backwardEdge r, ((p.1 (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c,
        ((p.2.1 r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (p.2.2.2 r c))
    { edges := (Finset.univ.biUnion fun r ↦ Finset.univ.image (fwdEdge r)) ∪
        (Finset.univ.biUnion fun r ↦ Finset.univ.image (backEdge r))
      existsUnique_black := existsUnique_two_blocks eb L.forwardEdge L.backwardEdge nextE
        Γ.blackEnd (fun z ↦ z.2.1) (fun _ ↦ rfl) (fun s ↦ L.blackEnd_eq s) p.1 fwdEdge backEdge
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun r u hu ↦ ⟨((p.1 r).1.orderIsoOfFin (pcard _)).symm ⟨u, hu⟩,
          congrArg Subtype.val (((p.1 r).1.orderIsoOfFin _).apply_symm_apply _)⟩)
        (fun s u hu ↦ ⟨((p.1 (nextIdx n L.pos s)).1ᶜ.orderIsoOfFin
            (card_compl_powersetCard _)).symm ⟨u, hu⟩,
          congrArg Subtype.val (((p.1 (nextIdx n L.pos s)).1ᶜ.orderIsoOfFin _).apply_symm_apply _)⟩)
        (fun _ _ ↦ Finset.orderEmbOfFin_mem _ _ _) (fun _ _ ↦ Finset.orderEmbOfFin_mem _ _ _)
        (fun r _ _ h ↦ ((p.1 r).1.orderEmbOfFin (pcard _)).injective h)
        (fun s _ _ h ↦
          ((p.1 (nextIdx n L.pos s)).1ᶜ.orderEmbOfFin (card_compl_powersetCard _)).injective h)
      existsUnique_white := existsUnique_two_blocks ew L.forwardEdge L.backwardEdge (Equiv.refl _)
        Γ.whiteEnd (fun z ↦ z.2.2) (fun _ ↦ rfl) (fun s ↦ (L.whiteEnd_eq s).symm) p.2.1 fwdEdge
        backEdge (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun r u hu ↦ ⟨(p.2.2.1 r).symm (((p.2.1 r).1.orderIsoOfFin (pcard _)).symm ⟨u, hu⟩), by
          dsimp [fwdEdge]; rw [Equiv.apply_symm_apply]
          exact congrArg Subtype.val (((p.2.1 r).1.orderIsoOfFin _).apply_symm_apply _)⟩)
        (fun s u hu ↦ ⟨(p.2.2.2 s).symm (((p.2.1 s).1ᶜ.orderIsoOfFin
            (card_compl_powersetCard _)).symm ⟨u, hu⟩), by
          dsimp [backEdge]; rw [Equiv.apply_symm_apply]
          exact congrArg Subtype.val (((p.2.1 s).1ᶜ.orderIsoOfFin _).apply_symm_apply _)⟩)
        (fun _ _ ↦ Finset.orderEmbOfFin_mem _ _ _) (fun _ _ ↦ Finset.orderEmbOfFin_mem _ _ _)
        (fun r _ _ h ↦ (p.2.2.1 r).injective (((p.2.1 r).1.orderEmbOfFin (pcard _)).injective h))
        (fun s _ _ h ↦ (p.2.2.2 s).injective
          (((p.2.1 s).1ᶜ.orderEmbOfFin (card_compl_powersetCard _)).injective h)) }
  have hbuild_fwd_pairs : ∀ (p : Param) (r : Fin n),
      (buildM p).edgePairs (L.forwardEdge r) = Finset.univ.image fun a : Fin k ↦
        ((p.1 r).1.orderEmbOfFin (pcard (p.1 r)) a,
         (p.2.1 r).1.orderEmbOfFin (pcard (p.2.1 r)) (p.2.2.1 r a)) := fun p r ↦ by
    ext ⟨i, j⟩; simp only [BlowupMatching.mem_edgePairs, buildM, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    refine ⟨?_, fun ⟨a, h⟩ ↦ Or.inl ⟨r, a, Prod.ext rfl
      (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩⟩
    rintro (⟨s, a, h⟩ | ⟨s, _, h⟩)
    · cases hL.forwardEdge_injective (congrArg Prod.fst h)
      exact ⟨a, Prod.ext (congrArg (fun z ↦ z.2.1) h) (congrArg (fun z ↦ z.2.2) h)⟩
    · exact absurd (congrArg Prod.fst h).symm (hL.forward_ne_backward r s)
  have hbuild_back_pairs : ∀ (p : Param) (r : Fin n),
      (buildM p).edgePairs (L.backwardEdge r) = Finset.univ.image fun c : Fin (N - k) ↦
        (((p.1 (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c,
         ((p.2.1 r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (p.2.2.2 r c)) := fun p r ↦ by
    ext ⟨i, j⟩; simp only [BlowupMatching.mem_edgePairs, buildM, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    refine ⟨?_, fun ⟨c, h⟩ ↦ Or.inr ⟨r, c, Prod.ext rfl
      (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩⟩
    rintro (⟨s, _, h⟩ | ⟨s, c, h⟩)
    · exact absurd (congrArg Prod.fst h) (hL.forward_ne_backward s r)
    · cases hL.backwardEdge_injective (congrArg Prod.fst h)
      exact ⟨c, Prod.ext (congrArg (fun z ↦ z.2.1) h) (congrArg (fun z ↦ z.2.2) h)⟩
  have hbuild_toMultiweb : ∀ p : Param, (buildM p).toMultiweb = m := fun p ↦
    Multiweb.ext <| funext fun e ↦ by
      rw [BlowupMatching.toMultiweb_mult, BlowupMatching.multiplicity_def]
      by_cases hf : ∃ r, L.forwardEdge r = e
      · obtain ⟨r, rfl⟩ := hf
        rw [L.loopMultiweb_mult_forward hL hk r, hbuild_fwd_pairs p r,
          Finset.card_image_of_injective _ (fun _ _ h ↦
            ((p.1 r).1.orderEmbOfFin (pcard _)).injective (congrArg Prod.fst h)), Finset.card_fin]
      · by_cases hb : ∃ r, L.backwardEdge r = e
        · obtain ⟨r, rfl⟩ := hb
          rw [L.loopMultiweb_mult_backward hL hk r, hbuild_back_pairs p r,
            Finset.card_image_of_injective _ (fun _ _ h ↦
              (((p.1 _).1ᶜ).orderEmbOfFin (card_compl_powersetCard _)).injective
                (congrArg Prod.fst h)), Finset.card_fin]
        · push Not at hf hb; rw [L.loopMultiweb_mult_of_not_mem hL hk hf hb, Finset.card_eq_zero]
          ext ⟨_, _⟩; simp only [BlowupMatching.mem_edgePairs, Finset.notMem_empty, iff_false]
          intro hm; rcases Finset.mem_union.mp hm with hxf | hxb
          · obtain ⟨r, -, hxr⟩ := Finset.mem_biUnion.mp hxf
            obtain ⟨_, -, h⟩ := Finset.mem_image.mp hxr; exact hf r (congrArg Prod.fst h)
          · obtain ⟨r, -, hxs⟩ := Finset.mem_biUnion.mp hxb
            obtain ⟨_, -, h⟩ := Finset.mem_image.mp hxs; exact hb r (congrArg Prod.fst h)
  have hm_fwd_b : ∀ (p : Param) (r : Fin n), (buildM p).multiplicity (L.forwardEdge r) = k :=
    fun p r ↦ by rw [← (buildM p).toMultiweb_mult, hbuild_toMultiweb p, L.loopMultiweb_mult_forward]
  have hm_back_b : ∀ (p : Param) (r : Fin n),
      (buildM p).multiplicity (L.backwardEdge r) = N - k := fun p r ↦ by
    rw [← (buildM p).toMultiweb_mult, hbuild_toMultiweb p, L.loopMultiweb_mult_backward]
  have hbuild_fwd_info : ∀ (p : Param) (r : Fin n),
      (buildM p).blackIndicesAbove (L.forwardEdge r) = (p.1 r).1 ∧
        (buildM p).whiteIndicesAbove (L.forwardEdge r) = (p.2.1 r).1 ∧
        (buildM p).sigmaEdgePerm (L.forwardEdge r) =
          (finCongr (hm_fwd_b p r).symm).permCongr (p.2.2.1 r) :=
    fun p r ↦ sigmaEdgePerm_of_edgePairs (buildM p) (L.forwardEdge r) (hm_fwd_b p r)
      (pcard (p.1 r)) (pcard (p.2.1 r)) (p.2.2.1 r) (hbuild_fwd_pairs p r)
  have hbuild_back_info : ∀ (p : Param) (r : Fin n),
      (buildM p).blackIndicesAbove (L.backwardEdge r) = (p.1 (nextIdx n L.pos r)).1ᶜ ∧
        (buildM p).whiteIndicesAbove (L.backwardEdge r) = (p.2.1 r).1ᶜ ∧
        (buildM p).sigmaEdgePerm (L.backwardEdge r) =
          (finCongr (hm_back_b p r).symm).permCongr (p.2.2.2 r) :=
    fun p r ↦ sigmaEdgePerm_of_edgePairs (buildM p) (L.backwardEdge r) (hm_back_b p r)
      (card_compl_powersetCard _) (card_compl_powersetCard _) (p.2.2.2 r) (hbuild_back_pairs p r)
  have hbij : ∃ eP : Param ≃ {M : BlowupMatching Γ N // M.toMultiweb = m},
      ∀ p : Param, (eP p).1 = buildM p := by
    refine ⟨Equiv.ofBijective (fun p ↦ ⟨buildM p, hbuild_toMultiweb p⟩) ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · intro p₁ p₂ h
      have hM_eq : buildM p₁ = buildM p₂ := congrArg Subtype.val h
      have hI : p₁.1 = p₂.1 := funext fun r ↦ Subtype.ext <| by
        rw [← (hbuild_fwd_info p₁ r).1, ← (hbuild_fwd_info p₂ r).1, hM_eq]
      have hJ : p₁.2.1 = p₂.2.1 := funext fun r ↦ Subtype.ext <| by
        rw [← (hbuild_fwd_info p₁ r).2.1, ← (hbuild_fwd_info p₂ r).2.1, hM_eq]
      have hperm : ∀ {M₁ M₂ : BlowupMatching Γ N} {e : Γ.E} {m' : ℕ}
          {τ₁ τ₂ : Equiv.Perm (Fin m')} (hd₁ : M₁.multiplicity e = m')
          (hd₂ : M₂.multiplicity e = m') (hEq : M₁ = M₂)
          (he₁ : M₁.sigmaEdgePerm e = (finCongr hd₁.symm).permCongr τ₁)
          (he₂ : M₂.sigmaEdgePerm e = (finCongr hd₂.symm).permCongr τ₂), τ₁ = τ₂ := by
        rintro M₁ _ e m' τ₁ τ₂ hd₁ hd₂ rfl he₁ he₂
        cases Subsingleton.elim hd₁ hd₂
        exact Equiv.ext fun u ↦ Fin.ext
          (by simpa [Equiv.permCongr_apply] using
            congrArg (fun f : Equiv.Perm _ ↦ (f (u.cast hd₁.symm)).val) (he₁.symm.trans he₂))
      have hτ : p₁.2.2.1 = p₂.2.2.1 := funext fun r ↦ hperm (hm_fwd_b p₁ r) (hm_fwd_b p₂ r)
        hM_eq (hbuild_fwd_info p₁ r).2.2 (hbuild_fwd_info p₂ r).2.2
      have hρ : p₁.2.2.2 = p₂.2.2.2 := funext fun r ↦ hperm (hm_back_b p₁ r) (hm_back_b p₂ r)
        hM_eq (hbuild_back_info p₁ r).2.2 (hbuild_back_info p₂ r).2.2
      rcases p₁ with ⟨_, _, _, _⟩; rcases p₂ with ⟨_, _, _, _⟩
      dsimp only at hI hJ hτ hρ; subst hI hJ hτ hρ; rfl
    · rintro ⟨M, hM⟩
      have hm_fwd : ∀ r, M.multiplicity (L.forwardEdge r) = k := fun r ↦ by
        rw [← M.toMultiweb_mult, hM, L.loopMultiweb_mult_forward hL hk r]
      have hm_back : ∀ r, M.multiplicity (L.backwardEdge r) = N - k := fun r ↦ by
        rw [← M.toMultiweb_mult, hM, L.loopMultiweb_mult_backward hL hk r]
      let I : Fin n → Set.powersetCard (Fin N) k := fun r ↦
        ⟨M.blackIndicesAbove (L.forwardEdge r), (M.card_blackIndicesAbove _).trans (hm_fwd r)⟩
      let J : Fin n → Set.powersetCard (Fin N) k := fun r ↦
        ⟨M.whiteIndicesAbove (L.forwardEdge r), (M.card_whiteIndicesAbove _).trans (hm_fwd r)⟩
      let τ r := (finCongr (hm_fwd r)).permCongr (M.sigmaEdgePerm (L.forwardEdge r))
      let ρ r := (finCongr (hm_back r)).permCongr (M.sigmaEdgePerm (L.backwardEdge r))
      have hedge_mem : ∀ (e : Γ.E) {d : ℕ} (hm : M.multiplicity e = d)
          {sB sW : Finset (Fin N)} (hsB : sB.card = d) (hsW : sW.card = d)
          (hbSet : M.blackIndicesAbove e = sB) (hwSet : M.whiteIndicesAbove e = sW) (u : Fin d),
          (e, sB.orderEmbOfFin hsB u,
            sW.orderEmbOfFin hsW (((finCongr hm).permCongr (M.sigmaEdgePerm e)) u)) ∈ M.edges := by
        intro e d hm sB sW hsB hsW hbSet hwSet u
        let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
        let isoW := (M.whiteIndicesAbove e).orderIsoOfFin (M.card_whiteIndicesAbove e)
        rw [← orderIso_cast_eq_orderEmbOfFin (M.card_blackIndicesAbove e) hsB hbSet hm u,
          ← orderIso_cast_eq_orderEmbOfFin (M.card_whiteIndicesAbove e) hsW hwSet hm _]
        have hpa : (((finCongr hm).permCongr (M.sigmaEdgePerm e)) u).cast hm.symm =
            M.sigmaEdgePerm e (u.cast hm.symm) := by simp [Equiv.permCongr_apply]
        have hw_app : (isoW (isoW.symm (M.indicesAboveEquiv e (isoB (u.cast hm.symm))))).1 =
            (M.indicesAboveEquiv e (isoB (u.cast hm.symm))).1 :=
          congrArg Subtype.val (isoW.apply_symm_apply _)
        rw [hpa, M.sigmaEdgePerm_def]
        change (e, (isoB (u.cast hm.symm)).1,
          (isoW (isoW.symm (M.indicesAboveEquiv e (isoB (u.cast hm.symm))))).1) ∈ M.edges
        rw [hw_app]
        exact BlowupMatching.mem_edgePairs.mp
          (mem_edgePairs_indicesAboveEquiv M e (isoB (u.cast hm.symm)))
      refine ⟨(I, J, τ, ρ), Subtype.ext <| blowupMatching_eq_of_subset fun x hx ↦ ?_⟩
      rcases Finset.mem_union.mp hx with hxf | hxb
      · obtain ⟨r, -, hxr⟩ := Finset.mem_biUnion.mp hxf
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxr
        exact hedge_mem (L.forwardEdge r) (hm_fwd r) (pcard (I r)) (pcard (J r)) rfl rfl a
      · obtain ⟨r, -, hxs⟩ := Finset.mem_biUnion.mp hxb
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hxs
        have hcb : M.blackIndicesAbove (L.backwardEdge r) = (I (nextIdx n L.pos r)).1ᶜ :=
          Finset.eq_of_subset_of_card_le (fun i hi ↦ Finset.mem_compl.mpr fun hif ↦ by
            dsimp only [I] at hif
            obtain ⟨_, hm1, hi1⟩ := mem_blackIndicesAbove_iff.mp hi
            obtain ⟨_, hm2, hi2⟩ := mem_blackIndicesAbove_iff.mp hif
            exact hL.forward_ne_backward _ _ (congrArg Prod.fst <|
              (M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hm2)
                (L.blackEnd_eq r).symm hi2).trans
                (M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hm1) rfl hi1).symm))
            (by rw [card_compl_powersetCard, M.card_blackIndicesAbove, hm_back])
        have hcw : M.whiteIndicesAbove (L.backwardEdge r) = (J r).1ᶜ :=
          Finset.eq_of_subset_of_card_le (fun j hj ↦ Finset.mem_compl.mpr fun hjf ↦ by
            dsimp only [J] at hjf
            obtain ⟨_, hm1, hj1⟩ := mem_whiteIndicesAbove_iff.mp hj
            obtain ⟨_, hm2, hj2⟩ := mem_whiteIndicesAbove_iff.mp hjf
            exact hL.forward_ne_backward _ _ (congrArg Prod.fst <|
              (M.eq_whiteEdge_of_mem (BlowupMatching.mem_edgePairs.mp hm2)
                (L.whiteEnd_eq r) hj2).trans
                (M.eq_whiteEdge_of_mem (BlowupMatching.mem_edgePairs.mp hm1) rfl hj1).symm))
            (by rw [card_compl_powersetCard, M.card_whiteIndicesAbove, hm_back])
        exact hedge_mem (L.backwardEdge r) (hm_back r)
          (card_compl_powersetCard _) (card_compl_powersetCard _) hcb hcw c
  obtain ⟨eP, heP⟩ := hbij
  rw [blowupMultiwebTrace_def]
  rw [Finset.sum_subtype (Finset.univ.filter fun M : BlowupMatching Γ N ↦
        M.toMultiweb = L.loopMultiweb hL hk)
      (p := fun M ↦ M.toMultiweb = m) (fun _ ↦ by simp [m])
      (fun M ↦ (M.blowupSign cil : R) * M.connectionWeight Φ.toGraphConnection),
    ← Equiv.sum_comp eP]
  simp_rw [heP]
  let ψ (e : Γ.E) (i j : Fin N) : R := (Φ e).1 i j
  have hdet_col : ∀ {d : ℕ} (e : Γ.E) (f g : Fin d → Fin N),
      (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ a : Fin d, ψ e (f a) (g (σ a))) = ((Φ e).1.submatrix f g).det := fun e f g ↦ by
    rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
  have hterm_p : ∀ I J τ ρ,
      ((buildM (I, J, τ, ρ)).blowupSign cil : R) *
        (buildM (I, J, τ, ρ)).connectionWeight Φ.toGraphConnection =
      (L.loopSign cil N k hk : R) *
        (∏ r : Fin n, ((Equiv.Perm.sign (shufflePerm hk (I r)) : ℤ) : R) *
          ((Equiv.Perm.sign (shufflePerm hk (J r)) : ℤ) : R)) *
        (∏ r : Fin n,
          (((Equiv.Perm.sign (τ r) : ℤ) : R) *
            ∏ a : Fin k, ψ (L.forwardEdge r) ((I r).1.orderEmbOfFin (pcard (I r)) a)
              ((J r).1.orderEmbOfFin (pcard (J r)) (τ r a))) *
          (((Equiv.Perm.sign (ρ r) : ℤ) : R) *
            ∏ c : Fin (N - k), ψ (L.backwardEdge r)
              (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
              (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (ρ r c)))) := by
    intro I J τ ρ; let M' := buildM (I, J, τ, ρ)
    have hM' : M'.toMultiweb = m := hbuild_toMultiweb _
    have hwt : M'.connectionWeight Φ.toGraphConnection =
        ∏ r : Fin n,
          (∏ a : Fin k, ψ (L.forwardEdge r) ((I r).1.orderEmbOfFin (pcard (I r)) a)
            ((J r).1.orderEmbOfFin (pcard (J r)) (τ r a))) *
          (∏ c : Fin (N - k), ψ (L.backwardEdge r)
            (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
            (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (ρ r c))) := by
      rw [M'.connectionWeight_def]
      simp only [GLConnection.toGraphConnection_apply]
      dsimp only [M', buildM]
      rw [Finset.prod_union, Finset.prod_biUnion, Finset.prod_biUnion, ← Finset.prod_mul_distrib]
      · exact Finset.prod_congr rfl fun r _ ↦ congrArg₂ (· * ·)
          (Finset.prod_image fun _ _ _ _ h ↦
            ((I r).1.orderEmbOfFin (pcard _)).injective
              (congrArg (fun z : BlowupEdge Γ N ↦ z.2.1) h))
          (Finset.prod_image fun _ _ _ _ h ↦
            (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _)).injective
              (congrArg (fun z : BlowupEdge Γ N ↦ z.2.1) h))
      · intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
          let ⟨_, _, h1⟩ := Finset.mem_image.mp hx₁; let ⟨_, _, h2⟩ := Finset.mem_image.mp hx₂
          hne (hL.backwardEdge_injective ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))
      · intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
          let ⟨_, _, h1⟩ := Finset.mem_image.mp hx₁; let ⟨_, _, h2⟩ := Finset.mem_image.mp hx₂
          hne (hL.forwardEdge_injective ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))
      · exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
          let ⟨r₁, _, h₁⟩ := Finset.mem_biUnion.mp hx₁; let ⟨_, _, ha⟩ := Finset.mem_image.mp h₁
          let ⟨r₂, _, h₂⟩ := Finset.mem_biUnion.mp hx₂; let ⟨_, _, hc⟩ := Finset.mem_image.mp h₂
          hL.forward_ne_backward r₁ r₂ ((congrArg Prod.fst ha).trans (congrArg Prod.fst hc).symm)
    have hsign_e : (∏ e : Γ.E, Equiv.Perm.sign (M'.sigmaEdgePerm e)) =
        (∏ r : Fin n, Equiv.Perm.sign (τ r)) * (∏ r : Fin n, Equiv.Perm.sign (ρ r)) := by
      let S := (Finset.univ.image L.forwardEdge) ∪ (Finset.univ.image L.backwardEdge)
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · rw [Finset.prod_union, Finset.prod_image (fun _ _ _ _ h ↦ hL.forwardEdge_injective h),
          Finset.prod_image (fun _ _ _ _ h ↦ hL.backwardEdge_injective h)]
        · exact congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun r _ ↦ by
              rw [(hbuild_fwd_info _ r).2.2, Equiv.Perm.sign_permCongr])
            (Finset.prod_congr rfl fun r _ ↦ by
              rw [(hbuild_back_info _ r).2.2, Equiv.Perm.sign_permCongr])
        · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
            let ⟨r, _, hr⟩ := Finset.mem_image.mp h1; let ⟨s, _, hs⟩ := Finset.mem_image.mp h2
            hL.forward_ne_backward r s (hr.trans hs.symm)
      · intro e _ hnot; simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, not_or, not_exists] at hnot
        have hm0 : M'.multiplicity e = 0 := by
          rw [← M'.toMultiweb_mult, hM']; exact L.loopMultiweb_mult_of_not_mem hL hk hnot.1 hnot.2
        have : Subsingleton (Equiv.Perm (Fin (M'.multiplicity e))) := by rw [hm0]; infer_instance
        rw [Subsingleton.elim (M'.sigmaEdgePerm e) 1, Equiv.Perm.sign_one]
    have hsign_b : (∏ b : Γ.B, Equiv.Perm.sign (M'.sigmaBlackPerm cil b)) =
        ∏ r : Fin n, Equiv.Perm.sign (shufflePerm hk (I r)) *
          (if (cil.blackPos (L.forwardEdge r)).val <
              (cil.blackPos (L.backwardEdge (prevIdx n L.pos r))).val
          then 1 else Equiv.Perm.sign (blockSwapPerm N k hk)) := by
      rw [← Equiv.prod_comp eb (fun b ↦ Equiv.Perm.sign (M'.sigmaBlackPerm cil b))]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hbk : Γ.blackEnd (L.backwardEdge (prevIdx n L.pos r)) =
          Γ.blackEnd (L.forwardEdge r) := by
        rw [L.blackEnd_eq]; congr 2; exact nextIdx_prevIdx n L.pos r
      have hcb := (hbuild_back_info (I, J, τ, ρ) (prevIdx n L.pos r)).1
      rw [nextIdx_prevIdx] at hcb
      have hval : ((cil.blackOrder (Γ.blackEnd (L.forwardEdge r))).symm
          ⟨L.backwardEdge (prevIdx n L.pos r), hbk⟩).val =
          (cil.blackPos (L.backwardEdge (prevIdx n L.pos r))).val := by
        have : ∀ {b : Γ.B} (e : Γ.E) (he : Γ.blackEnd e = b),
            ((cil.blackOrder b).symm ⟨e, he⟩).val = (cil.blackPos e).val := by
          rintro _ e rfl; exact congrArg Fin.val (cil.blackPos_def e).symm
        exact this _ hbk
      rw [← hval, cil.blackPos_def (L.forwardEdge r)]
      exact sigmaVertexPerm_loopMultiweb hk Γ.blackEnd _ (cil.blackOrder _) (L.forwardEdge r)
        (L.backwardEdge (prevIdx n L.pos r)) rfl hbk (hL.forward_ne_backward _ _)
        M'.blackIndicesAbove (M'.blackSlot cil _) (fun e he i hi ↦ by
          obtain ⟨_, hij, rfl⟩ := mem_blackIndicesAbove_iff.mp hi
          rw [BlowupMatching.blackSlot_def]; congr 1; apply Subtype.ext
          exact congrArg Prod.fst
            (M'.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij) he rfl).symm)
        (I r) (hbuild_fwd_info _ r).1 hcb (M'.sigmaBlackPerm cil _)
          (M'.sigmaBlackPerm_strictMono cil _)
    have hsign_w : (∏ w : Γ.W, Equiv.Perm.sign (M'.sigmaWhitePerm cil w)) =
        ∏ r : Fin n, Equiv.Perm.sign (shufflePerm hk (J r)) *
          (if (cil.whitePos (L.forwardEdge r)).val < (cil.whitePos (L.backwardEdge r)).val
          then 1 else Equiv.Perm.sign (blockSwapPerm N k hk)) := by
      rw [← Equiv.prod_comp ew (fun w ↦ Equiv.Perm.sign (M'.sigmaWhitePerm cil w))]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hwk : Γ.whiteEnd (L.backwardEdge r) = Γ.whiteEnd (L.forwardEdge r) :=
        (L.whiteEnd_eq r).symm
      have hval : ((cil.whiteOrder (Γ.whiteEnd (L.forwardEdge r))).symm
          ⟨L.backwardEdge r, hwk⟩).val = (cil.whitePos (L.backwardEdge r)).val := by
        have : ∀ {w : Γ.W} (e : Γ.E) (he : Γ.whiteEnd e = w),
            ((cil.whiteOrder w).symm ⟨e, he⟩).val = (cil.whitePos e).val := by
          rintro _ e rfl; exact congrArg Fin.val (cil.whitePos_def e).symm
        exact this _ hwk
      rw [← hval, cil.whitePos_def (L.forwardEdge r)]
      exact sigmaVertexPerm_loopMultiweb hk Γ.whiteEnd _ (cil.whiteOrder _) (L.forwardEdge r)
        (L.backwardEdge r) rfl hwk (hL.forward_ne_backward _ _)
        M'.whiteIndicesAbove (M'.whiteSlot cil _) (fun e he j hj ↦ by
          obtain ⟨_, hij, rfl⟩ := mem_whiteIndicesAbove_iff.mp hj
          rw [BlowupMatching.whiteSlot_def]; congr 1; apply Subtype.ext
          exact congrArg Prod.fst
            (M'.eq_whiteEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij) he rfl).symm)
        (J r) (hbuild_fwd_info _ r).2.1 (hbuild_back_info _ r).2.1
        (M'.sigmaWhitePerm cil _) (M'.sigmaWhitePerm_strictMono cil _)
    have hbu : M'.blowupSignUnits cil =
        L.loopSign cil N k hk *
          (∏ r : Fin n, Equiv.Perm.sign (shufflePerm hk (I r)) *
            Equiv.Perm.sign (shufflePerm hk (J r))) *
          (∏ r : Fin n, Equiv.Perm.sign (τ r)) * (∏ r : Fin n, Equiv.Perm.sign (ρ r)) := by
      rw [M'.blowupSignUnits_def, hsign_e, hsign_b, hsign_w, L.loopSign_def]
      simp only [Finset.prod_mul_distrib, prevIdx]; ac_rfl
    let cR : ℤˣ →* R := (Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)
    have hsign_R : (M'.blowupSign cil : R) =
        (L.loopSign cil N k hk : R) *
          (∏ r : Fin n, ((Equiv.Perm.sign (shufflePerm hk (I r)) : ℤ) : R) *
            ((Equiv.Perm.sign (shufflePerm hk (J r)) : ℤ) : R)) *
          (∏ r : Fin n, ((Equiv.Perm.sign (τ r) : ℤ) : R)) *
          (∏ r : Fin n, ((Equiv.Perm.sign (ρ r) : ℤ) : R)) := by
      rw [M'.blowupSign_def]; change cR (M'.blowupSignUnits cil) = _
      rw [hbu, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
      simp_rw [map_mul]; rfl
    rw [show (buildM (I, J, τ, ρ)).connectionWeight Φ.toGraphConnection =
      M'.connectionWeight Φ.toGraphConnection from rfl,
      show ((buildM (I, J, τ, ρ)).blowupSign cil : R) = (M'.blowupSign cil : R) from rfl,
      hsign_R, hwt]
    simp only [Finset.prod_mul_distrib]; ac_rfl
  change ∑ p : Param, ((buildM p).blowupSign cil : R) *
    (buildM p).connectionWeight Φ.toGraphConnection = _
  dsimp only [Param]
  simp_rw [Fintype.sum_prod_type]
  rw [trace_exteriorPower_monodromy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp_rw [hterm_p I J, ← Finset.mul_sum]
  rw [show (∑ τ : Fin n → Equiv.Perm (Fin k), ∑ ρ : Fin n → Equiv.Perm (Fin (N - k)),
        ∏ r : Fin n,
          (((Equiv.Perm.sign (τ r) : ℤ) : R) *
            ∏ a : Fin k, ψ (L.forwardEdge r) ((I r).1.orderEmbOfFin (pcard (I r)) a)
              ((J r).1.orderEmbOfFin (pcard (J r)) (τ r a))) *
          (((Equiv.Perm.sign (ρ r) : ℤ) : R) *
            ∏ c : Fin (N - k), ψ (L.backwardEdge r)
              (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
              (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (ρ r c)))) =
      (∏ r : Fin n, ∑ τr : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign τr : ℤ) : R) *
          ∏ a : Fin k, ψ (L.forwardEdge r) ((I r).1.orderEmbOfFin (pcard (I r)) a)
            ((J r).1.orderEmbOfFin (pcard (J r)) (τr a))) *
      (∏ r : Fin n, ∑ ρr : Equiv.Perm (Fin (N - k)),
        ((Equiv.Perm.sign ρr : ℤ) : R) *
          ∏ c : Fin (N - k), ψ (L.backwardEdge r)
            (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
            (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (ρr c))) from by
    trans (∑ τ : Fin n → Equiv.Perm (Fin k), ∑ ρ : Fin n → Equiv.Perm (Fin (N - k)),
      (∏ r : Fin n,
        ((Equiv.Perm.sign (τ r) : ℤ) : R) *
          ∏ a : Fin k, ψ (L.forwardEdge r) ((I r).1.orderEmbOfFin (pcard (I r)) a)
            ((J r).1.orderEmbOfFin (pcard (J r)) (τ r a))) *
      (∏ r : Fin n,
        ((Equiv.Perm.sign (ρ r) : ℤ) : R) *
          ∏ c : Fin (N - k), ψ (L.backwardEdge r)
            (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
            (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (ρ r c))))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.prod_mul_distrib
    · rw [← Finset.sum_mul_sum]
      exact congrArg₂ (· * ·)
        (Fintype.prod_sum fun r (τr : Equiv.Perm (Fin k)) ↦ ((Equiv.Perm.sign τr : ℤ) : R) *
          ∏ a : Fin k, ψ (L.forwardEdge r) ((I r).1.orderEmbOfFin (pcard (I r)) a)
            ((J r).1.orderEmbOfFin (pcard (J r)) (τr a))).symm
        (Fintype.prod_sum fun r (ρr : Equiv.Perm (Fin (N - k))) ↦
          ((Equiv.Perm.sign ρr : ℤ) : R) *
          ∏ c : Fin (N - k), ψ (L.backwardEdge r)
            (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
            (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (ρr c))).symm]
  have hjac : ∀ r : Fin n,
      (∑ σ : Equiv.Perm (Fin (N - k)), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ c : Fin (N - k), ψ (L.backwardEdge r)
          (((I (nextIdx n L.pos r)).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) c)
          (((J r).1ᶜ).orderEmbOfFin (card_compl_powersetCard _) (σ c))) =
      ((Equiv.Perm.sign (shufflePerm hk (J r)) : ℤ) : R) *
        ((Equiv.Perm.sign (shufflePerm hk (I (nextIdx n L.pos r))) : ℤ) : R) *
        (Φ (L.backwardEdge r)).1.det *
        (((Φ (L.backwardEdge r))⁻¹.1).submatrix ((J r).1.orderEmbOfFin (pcard (J r)))
          ((I (nextIdx n L.pos r)).1.orderEmbOfFin
            (pcard (I (nextIdx n L.pos r))))).det := fun r ↦ by
    have h := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
      (Φ (L.backwardEdge r)).1 ((Φ (L.backwardEdge r))⁻¹).1
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (splitEquiv hk)
      (shufflePerm hk (J r)) (shufflePerm hk (I (nextIdx n L.pos r)))
    have hinl : ∀ K : Set.powersetCard (Fin N) k,
        (⇑(shufflePerm hk K) ∘ ⇑(splitEquiv hk) ∘ Sum.inl) = (K.1.orderEmbOfFin (pcard K)) :=
      fun K ↦ funext fun a ↦ by
        change finSumEquivOfFinset (pcard K) (card_compl_powersetCard K)
          ((splitEquiv hk).symm ((splitEquiv hk) (Sum.inl a))) = _
        rw [Equiv.symm_apply_apply, finSumEquivOfFinset_inl]
    have hinr : ∀ K : Set.powersetCard (Fin N) k,
        (⇑(shufflePerm hk K) ∘ ⇑(splitEquiv hk) ∘ Sum.inr) =
          ((K.1ᶜ).orderEmbOfFin (card_compl_powersetCard K)) :=
      fun K ↦ funext fun c ↦ by
        change finSumEquivOfFinset (pcard K) (card_compl_powersetCard K)
          ((splitEquiv hk).symm ((splitEquiv hk) (Sum.inr c))) = _
        rw [Equiv.symm_apply_apply, finSumEquivOfFinset_inr]
    rw [hinr, hinr, hinl, hinl] at h
    exact (hdet_col (L.backwardEdge r) _ _).trans h
  simp_rw [hdet_col (L.forwardEdge _), hjac]
  have hshift :
      (∏ r : Fin n, ((Equiv.Perm.sign (shufflePerm hk (I (nextIdx n L.pos r))) : ℤ) : R)) =
      ∏ r : Fin n, ((Equiv.Perm.sign (shufflePerm hk (I r)) : ℤ) : R) :=
    Equiv.prod_comp nextE (fun r ↦ ((Equiv.Perm.sign (shufflePerm hk (I r)) : ℤ) : R))
  have hsq : ∀ f : Fin n → Set.powersetCard (Fin N) k,
      (∏ r, ((Equiv.Perm.sign (shufflePerm hk (f r)) : ℤ) : R)) *
        (∏ r, ((Equiv.Perm.sign (shufflePerm hk (f r)) : ℤ) : R)) = 1 := fun f ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun r _ ↦ by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  calc _ = (L.loopSign cil N k hk : R) *
        ((∏ r, ((Equiv.Perm.sign (shufflePerm hk (I r)) : ℤ) : R)) *
          (∏ r, ((Equiv.Perm.sign (shufflePerm hk (I (nextIdx n L.pos r))) : ℤ) : R))) *
        ((∏ r, ((Equiv.Perm.sign (shufflePerm hk (J r)) : ℤ) : R)) *
          (∏ r, ((Equiv.Perm.sign (shufflePerm hk (J r)) : ℤ) : R))) *
        (∏ r, (Φ (L.backwardEdge r)).1.det) *
        ((∏ r, ((Φ (L.forwardEdge r)).1.submatrix ((I r).1.orderEmbOfFin (pcard (I r)))
          ((J r).1.orderEmbOfFin (pcard (J r)))).det) *
         (∏ r, (((Φ (L.backwardEdge r))⁻¹.1).submatrix ((J r).1.orderEmbOfFin (pcard (J r)))
          ((I (nextIdx n L.pos r)).1.orderEmbOfFin
            (pcard (I (nextIdx n L.pos r))))).det)) := by ac_rfl
    _ = _ := by rw [hshift, hsq I, hsq J, mul_one, mul_one]

/-- Specialization of `blowupMultiwebTrace_loopMultiweb` to `SL_N` backward edges (Eq. (15),
`main.tex:345`). -/
theorem blowupMultiwebTrace_loopMultiweb_slN {Γ : BipartiteRibbonGraph.{u}}
    {n N k : ℕ} (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) (hk : k ≤ N)
    (cil : Ciliation Γ) (Φ : GLConnection Γ N R)
    (hSL : ∀ r : Fin n, (Φ (L.backwardEdge r)).1.det = 1) :
    blowupMultiwebTrace (L.loopMultiweb hL hk) cil Φ.toGraphConnection =
      (L.loopSign cil N k hk : R) *
        LinearMap.trace R (⋀[R]^k (EdgeSpace N R))
          (exteriorPower.map k (Φ.monodromyMatrix L).mulVecLin) := by
  rw [blowupMultiwebTrace_loopMultiweb L hL hk cil Φ, Finset.prod_eq_one (fun r _ ↦ hSL r),
    mul_one]

/-- Field-level `multiwebTrace` formula for `loop_k` with `SL_N` backward edges
(Eq. (10) = Eq. (15), `main.tex:345`). -/
theorem multiwebTrace_loopMultiweb_slN {K : Type v} [Field K] [CharZero K]
    {Γ : BipartiteRibbonGraph.{u}} {n N k : ℕ}
    (L : BipartiteLoop Γ n) (hL : L.IsSpanningSimple) (hN : 0 < N) (hk : k ≤ N)
    (cil : Ciliation Γ) (Φ : GLConnection Γ N K)
    (hSL : ∀ r : Fin n, (Φ (L.backwardEdge r)).1.det = 1) :
    multiwebTrace (L.loopMultiweb hL hk) hN cil Φ.toGraphConnection =
      (L.loopSign cil N k hk : K) *
        LinearMap.trace K (⋀[K]^k (EdgeSpace N K))
          (exteriorPower.map k (Φ.monodromyMatrix L).mulVecLin) := by
  rw [multiwebTrace_eq_blowupMultiwebTrace, blowupMultiwebTrace_loopMultiweb_slN L hL hk cil Φ hSL]

/-- Fiber order at black vertices of `cycleRibbonGraph n hn`. -/
def cycleBlackOrder (n : ℕ) (hn : 0 < n) (b : Fin n) :
    Fin 2 ≃ {e : Fin n ⊕ Fin n // Sum.elim id (nextIdx n hn) e = b} where
  toFun k := if k = 0 then ⟨Sum.inl b, rfl⟩ else ⟨Sum.inr (prevIdx n hn b), nextIdx_prevIdx n hn b⟩
  invFun | ⟨Sum.inl _, _⟩ => 0 | ⟨Sum.inr _, _⟩ => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨r | r, h⟩
    · dsimp at h; subst h; rfl
    · dsimp at h; subst h; simp [prevIdx_nextIdx]

/-- Fiber order at white vertices of `cycleRibbonGraph n hn`. -/
def cycleWhiteOrder (n : ℕ) (w : Fin n) : Fin 2 ≃ {e : Fin n ⊕ Fin n // Sum.elim id id e = w} where
  toFun k := if k = 0 then ⟨Sum.inl w, rfl⟩ else ⟨Sum.inr w, rfl⟩
  invFun | ⟨Sum.inl _, _⟩ => 0 | ⟨Sum.inr _, _⟩ => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by rintro ⟨r | r, h⟩ <;> { dsimp at h; subst h; rfl }

/-- Canonical `2n`-edge bipartite cycle graph `b_0 → w_0 → b_1 → ⋯ → w_{n-1} → b_0`. -/
@[expose] def cycleRibbonGraph (n : ℕ) (hn : 0 < n) : BipartiteRibbonGraph.{0} where
  E := Fin n ⊕ Fin n; B := Fin n; W := Fin n
  fintypeE := inferInstance; fintypeB := inferInstance; fintypeW := inferInstance
  decidableEqE := inferInstance; decidableEqB := inferInstance; decidableEqW := inferInstance
  blackEnd := Sum.elim id (nextIdx n hn); whiteEnd := Sum.elim id id
  rotB := permOfFiberEquiv (Sum.elim id (nextIdx n hn)) (cycleBlackOrder n hn) (finRotate 2)
  rotW := permOfFiberEquiv (Sum.elim id id) (cycleWhiteOrder n) (finRotate 2)
  blackEnd_surjective b := ⟨Sum.inl b, rfl⟩; whiteEnd_surjective w := ⟨Sum.inl w, rfl⟩
  isCycleOn_rotB := isCycleOn_permOfFiberEquiv (by decide) _ _ _ (Or.inl rfl)
  isCycleOn_rotW := isCycleOn_permOfFiberEquiv (by decide) _ _ _ (Or.inl rfl)

/-- Canonical ciliation on `cycleRibbonGraph n hn` starting at forward edges `Sum.inl`. -/
def cycleCiliation (n : ℕ) (hn : 0 < n) : Ciliation (cycleRibbonGraph n hn) where
  firstBlack b := ⟨Sum.inl b, rfl⟩
  firstWhite w := ⟨Sum.inl w, rfl⟩

/-- Canonical spanning simple loop `cycleLoop n hn` of length `2n` on `cycleRibbonGraph n hn`. -/
@[expose] def cycleLoop (n : ℕ) (hn : 0 < n) : BipartiteLoop (cycleRibbonGraph n hn) n where
  pos := hn; forwardEdge := Sum.inl; backwardEdge := Sum.inr
  whiteEnd_eq _ := rfl; blackEnd_eq _ := rfl

@[simp]
theorem cycleLoop_forwardEdge (n : ℕ) (hn : 0 < n) (r : Fin n) :
    (cycleLoop n hn).forwardEdge r = Sum.inl r := rfl

@[simp]
theorem cycleLoop_backwardEdge (n : ℕ) (hn : 0 < n) (r : Fin n) :
    (cycleLoop n hn).backwardEdge r = Sum.inr r := rfl

/-- `cycleLoop n hn` is spanning and simple on `cycleRibbonGraph n hn`. -/
theorem cycleLoop_isSpanningSimple (n : ℕ) (hn : 0 < n) : (cycleLoop n hn).IsSpanningSimple :=
  ⟨Function.bijective_id, Function.bijective_id, fun _ _ ↦ Sum.inl_ne_inr⟩

end LoopMultiwebMonodromy

section NonSLNCounterexample

/-- Explicit `GL_2(ℚ)` connection on `cycleRibbonGraph 1` assigning `I_2` to the forward edge and
`2 • I_2` (`det = 4`) to the backward edge. -/
def nonSL2BackwardConnection : GLConnection (cycleRibbonGraph 1 (by decide)) 2 ℚ :=
  Sum.elim (fun _ ↦ 1)
    (fun _ ↦ ⟨(2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ),
      (2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ),
      by simp [Algebra.smul_def, ← map_mul],
      by simp [Algebra.smul_def, ← map_mul]⟩)

/-- **Sharpness / counterexample to literal Eq. (15) without `hSL` (`main.tex:345`)**: on
`cycleRibbonGraph 1` (`N = 2, k = 1`) with `nonSL2BackwardConnection` (`Φ_fwd = I_2`,
`Φ_back = 2 • I_2`, `det = 4`), `blowupMultiwebTrace` equals `±4` whereas `tr(⋀^1 mon(loop)) = 1`,
so no sign `u : ℤˣ` reconciles `blowupMultiwebTrace` with `u * tr(⋀^k mon(loop))`. -/
theorem blowupMultiwebTrace_loopMultiweb_ne_unit_mul_trace_of_non_slN :
    let L := cycleLoop 1 (by decide)
    let cil := cycleCiliation 1 (by decide)
    let m₀ := L.loopMultiweb (cycleLoop_isSpanningSimple 1 (by decide)) (by decide : 1 ≤ 2)
    ∀ u : ℤˣ,
      blowupMultiwebTrace m₀ cil nonSL2BackwardConnection.toGraphConnection ≠
        (u : ℚ) *
          LinearMap.trace ℚ (⋀[ℚ]^1 (EdgeSpace 2 ℚ))
            (exteriorPower.map 1 (nonSL2BackwardConnection.monodromyMatrix L).mulVecLin) := by
  intro L cil m₀ u
  have htr_1 : ∀ M : Matrix (Fin 2) (Fin 2) ℚ,
      LinearMap.trace ℚ (⋀[ℚ]^1 (EdgeSpace 2 ℚ)) (exteriorPower.map 1 M.mulVecLin) = M.trace := by
    intro M
    rw [LinearMap.trace_eq_matrix_trace ℚ ((Pi.basisFun ℚ (Fin 2)).exteriorPower 1), Matrix.trace]
    simp_rw [Matrix.diag_apply, ← det_submatrix_eq_toMatrix_exteriorPower]
    let e1 : Fin 2 ≃ Set.powersetCard (Fin 2) 1 :=
      ⟨fun i ↦ ⟨{i}, Finset.card_singleton i⟩, fun s ↦ s.1.orderEmbOfFin s.2 0,
       fun i ↦ Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ 0),
       fun s ↦ Subtype.ext <| Finset.eq_of_subset_of_card_le
         (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact Finset.orderEmbOfFin_mem _ _ 0)
         (by rw [s.2, Finset.card_singleton])⟩
    rw [← Equiv.sum_comp e1, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.det_unique, Matrix.submatrix_apply, Matrix.diag_apply, Fin.default_eq_zero,
      show (e1 i).1.orderEmbOfFin (e1 i).2 0 = i from e1.left_inv i]
  have hmon : nonSL2BackwardConnection.monodromyMatrix L =
      (2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [GLConnection.monodromyMatrix_def, GLConnection.monodromy_def]
    dsimp only [L]
    simp [List.ofFn_succ, nonSL2BackwardConnection]
  have htr_mon : LinearMap.trace ℚ (⋀[ℚ]^1 (EdgeSpace 2 ℚ))
      (exteriorPower.map 1 (nonSL2BackwardConnection.monodromyMatrix L).mulVecLin) = 1 := by
    rw [htr_1, hmon, Matrix.trace]
    simp
  have hdet : (∏ r : Fin 1, (nonSL2BackwardConnection (L.backwardEdge r)).1.det) = (4 : ℚ) := by
    rw [Fintype.prod_unique]
    dsimp [L, nonSL2BackwardConnection]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  rw [blowupMultiwebTrace_loopMultiweb L (cycleLoop_isSpanningSimple 1 (by decide))
      (by decide : 1 ≤ 2) cil nonSL2BackwardConnection, hdet, htr_mon]
  rcases Int.units_eq_one_or (L.loopSign cil 2 1 (by decide)) with hs | hs <;>
    rcases Int.units_eq_one_or u with hu | hu <;> rw [hs, hu] <;> norm_num

/-- Field-level `multiwebTrace` counterexample to literal Eq. (15) without `hSL`
(`main.tex:345`). -/
theorem multiwebTrace_loopMultiweb_ne_unit_mul_trace_of_non_slN :
    let L := cycleLoop 1 (by decide)
    let cil := cycleCiliation 1 (by decide)
    let m₀ := L.loopMultiweb (cycleLoop_isSpanningSimple 1 (by decide)) (by decide : 1 ≤ 2)
    ∀ u : ℤˣ,
      multiwebTrace m₀ (by decide : 0 < 2) cil nonSL2BackwardConnection.toGraphConnection ≠
        (u : ℚ) *
          LinearMap.trace ℚ (⋀[ℚ]^1 (EdgeSpace 2 ℚ))
            (exteriorPower.map 1 (nonSL2BackwardConnection.monodromyMatrix L).mulVecLin) := by
  intro L cil m₀ u
  rw [multiwebTrace_eq_blowupMultiwebTrace]
  exact blowupMultiwebTrace_loopMultiweb_ne_unit_mul_trace_of_non_slN u

end NonSLNCounterexample

end Papers.arxiv_2408_12066
end
