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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2408_12066.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Multiwebs, Blowup Matchings, and Edge/Vertex Sign Permutations

Formalizes the multiweb and rank-`N` blowup graph structures of Section II.A
(Eqs. (10)–(13)) and Section IV of
Sri Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Multiwebs (`Multiweb`)**: edge multiplicity assignments `m : Γ.E → ℕ` summing to `N` at every
   black and white vertex, together with the normalization product `∏ e, (m_e)!`.
2. **Blowup matchings (`BlowupMatching`)**: dimer covers of the rank-`N` blowup graph on vertex sets
   `Γ.B × Fin N` and `Γ.W × Fin N`, their projection `BlowupMatching.toMultiweb`, and connection
   monomial weights `BlowupMatching.connectionWeight`.
3. **Edge and vertex permutations and inversion signs (Eqs. (11)–(13))**:
   `sigmaEdgePerm`, `sigmaBlackPerm`, `sigmaWhitePerm`, their exact parity identities in terms of
   `edgeInversions`, `blackVertexInversions`, and `whiteVertexInversions`, and the total blowup
   sign `blowupSign`.
4. **Reference lift (`DimerCover.liftBlowup`)**: canonical lift `ℛ̃` of a reference dimer cover `ℛ`
   to the blowup graph, proved to have zero edge/vertex inversions and unit blowup sign.

## Main declarations

- `Papers.arxiv_2408_12066.Multiweb`
- `Papers.arxiv_2408_12066.BlowupMatching`, `Papers.arxiv_2408_12066.BlowupMatching.toMultiweb`
- `Papers.arxiv_2408_12066.BlowupMatching.sigmaEdgePerm`,
  `Papers.arxiv_2408_12066.BlowupMatching.sign_sigmaEdgePerm`
- `Papers.arxiv_2408_12066.BlowupMatching.sigmaBlackPerm`,
  `Papers.arxiv_2408_12066.BlowupMatching.sign_sigmaBlackPerm`
- `Papers.arxiv_2408_12066.BlowupMatching.sigmaWhitePerm`,
  `Papers.arxiv_2408_12066.BlowupMatching.sign_sigmaWhitePerm`
- `Papers.arxiv_2408_12066.BlowupMatching.blowupSign`,
  `Papers.arxiv_2408_12066.BlowupMatching.blowupSign_eq_neg_one_pow`
- `Papers.arxiv_2408_12066.DimerCover.liftBlowup`,
  `Papers.arxiv_2408_12066.DimerCover.blowupSign_liftBlowup`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section II.A
  (lines 268–338, Eqs. (10)–(13)) and Section IV (lines 688–720).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv TauCeti
open scoped BigOperators

universe u v

/-! ### 1. Permutation Inversion Parity Helper -/

private theorem perm_sign_eq_pow_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1 : ℤˣ) ^
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
        p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Finset.prod_sigma']
  let ltSet : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2
  have hprod : (∏ x ∈ (Finset.univ : Finset (Fin n)).sigma Finset.Ioi,
        (if σ x.1 < σ x.2 then (1 : ℤˣ) else -1)) =
      ∏ p ∈ ltSet, (if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1) := by
    refine Finset.prod_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx⟩
    · intro x₁ _ x₂ _ h
      injection h with h₁ h₂
      cases x₁; cases x₂; subst h₁ h₂; rfl
    · intro p hp
      obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
      exact ⟨⟨p.1, p.2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, rfl⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      have hne : σ x.1 ≠ σ x.2 := σ.injective.ne hx.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, asymm hlt]
      · simp [hgt, asymm hgt]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_filter]

/-! ### 2. Multiwebs -/

section MultiwebsAndBlowup

variable (Γ : BipartiteRibbonGraph.{u}) (N : ℕ)

/-- A rank-`N` **multiweb** on `Γ` assigns a multiplicity `mult e : ℕ` to each edge `e : Γ.E`
such that the incident multiplicities sum to `N` at every black and white vertex. -/
@[ext]
structure Multiweb where
  /-- Edge multiplicity `m_e ∈ ℕ`. -/
  mult : Γ.E → ℕ
  /-- Sum of multiplicities at each black vertex equals `N`. -/
  sum_black : ∀ b : Γ.B, ∑ x : IncidentBlack Γ b, mult x.1 = N
  /-- Sum of multiplicities at each white vertex equals `N`. -/
  sum_white : ∀ w : Γ.W, ∑ x : IncidentWhite Γ w, mult x.1 = N

namespace Multiweb

variable {Γ N}

/-- Every edge multiplicity in a rank-`N` multiweb is at most `N`. -/
theorem mult_le (m : Multiweb Γ N) (e : Γ.E) : m.mult e ≤ N := by
  let x₀ : IncidentBlack Γ (Γ.blackEnd e) := ⟨e, rfl⟩
  calc
    m.mult e = (fun x : IncidentBlack Γ (Γ.blackEnd e) ↦ m.mult x.1) x₀ := rfl
    _ ≤ ∑ x : IncidentBlack Γ (Γ.blackEnd e), m.mult x.1 :=
      Finset.single_le_sum (f := fun x : IncidentBlack Γ (Γ.blackEnd e) ↦ m.mult x.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)
    _ = N := m.sum_black (Γ.blackEnd e)

/-- Finiteness of rank-`N` multiwebs on a finite bipartite ribbon graph. -/
instance instFinite : Finite (Multiweb Γ N) := by
  refine Finite.of_injective
    (fun (m : Multiweb Γ N) (e : Γ.E) ↦
      (⟨m.mult e, Nat.lt_succ_of_le (m.mult_le e)⟩ : Fin (N + 1)))
    fun m₁ m₂ h ↦ ?_
  ext e
  exact congrArg Fin.val (congrFun h e)

/-- Noncomputable `Fintype` instance on `Multiweb Γ N`. -/
noncomputable instance instFintype : Fintype (Multiweb Γ N) := Fintype.ofFinite _

/-- Decidable equality on `Multiweb Γ N`. -/
instance instDecidableEq : DecidableEq (Multiweb Γ N) :=
  fun m₁ m₂ ↦ decidable_of_iff (m₁.mult = m₂.mult) Multiweb.ext_iff.symm

/-- Normalization denominator `∏ e : Γ.E, (m_e)!` of a multiweb (Eq. (10)). -/
def factorialProd (m : Multiweb Γ N) : ℕ :=
  ∏ e : Γ.E, (m.mult e).factorial

/-- Definitional unfolding of `Multiweb.factorialProd`. -/
theorem factorialProd_def (m : Multiweb Γ N) :
    m.factorialProd = ∏ e : Γ.E, (m.mult e).factorial := by rfl

/-- `factorialProd m` is strictly positive. -/
theorem factorialProd_pos (m : Multiweb Γ N) : 0 < m.factorialProd :=
  Finset.prod_pos fun e _ ↦ Nat.factorial_pos (m.mult e)

end Multiweb

/-! ### 3. Blowup Matchings and Edge/Vertex Sign Permutations -/

/-- Edge type `Γ.E × Fin N × Fin N` of the rank-`N` blowup graph of `Γ`, where `(e, i, j)` connects
black blowup vertex `(Γ.blackEnd e, i)` to white blowup vertex `(Γ.whiteEnd e, j)`. -/
abbrev BlowupEdge : Type u := Γ.E × Fin N × Fin N

/-- A **dimer matching of the rank-`N` blowup graph** covers every black blowup vertex
`(b, i) : Γ.B × Fin N` once and every white blowup vertex `(w, j) : Γ.W × Fin N` once. -/
@[ext]
structure BlowupMatching where
  /-- Underlying finite set of matched blowup edges `(e, i, j)`. -/
  edges : Finset (BlowupEdge Γ N)
  /-- Every black blowup vertex `(b, i)` is covered by a unique edge in `edges`. -/
  existsUnique_black : ∀ (b : Γ.B) (i : Fin N),
    ∃! x : BlowupEdge Γ N, x ∈ edges ∧ Γ.blackEnd x.1 = b ∧ x.2.1 = i
  /-- Every white blowup vertex `(w, j)` is covered by a unique edge in `edges`. -/
  existsUnique_white : ∀ (w : Γ.W) (j : Fin N),
    ∃! x : BlowupEdge Γ N, x ∈ edges ∧ Γ.whiteEnd x.1 = w ∧ x.2.2 = j

namespace BlowupMatching

variable {Γ N}

/-- Finite enumeration of blowup matchings via injection into `Finset (BlowupEdge Γ N)`. -/
noncomputable instance instFintype : Fintype (BlowupMatching Γ N) :=
  Fintype.ofInjective BlowupMatching.edges fun _ _ h ↦ BlowupMatching.ext h

/-- Decidable equality on `BlowupMatching Γ N`. -/
instance instDecidableEq : DecidableEq (BlowupMatching Γ N) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.edges = M₂.edges) BlowupMatching.ext_iff.symm

/-- Unique blowup edge in `M` incident to `(b, i)`. -/
noncomputable def blackEdge (M : BlowupMatching Γ N) (b : Γ.B) (i : Fin N) : BlowupEdge Γ N :=
  (M.existsUnique_black b i).choose

/-- Unique blowup edge in `M` incident to `(w, j)`. -/
noncomputable def whiteEdge (M : BlowupMatching Γ N) (w : Γ.W) (j : Fin N) : BlowupEdge Γ N :=
  (M.existsUnique_white w j).choose

@[simp]
theorem blackEdge_mem (M : BlowupMatching Γ N) (b : Γ.B) (i : Fin N) :
    M.blackEdge b i ∈ M.edges :=
  (M.existsUnique_black b i).choose_spec.1.1

@[simp]
theorem blackEnd_blackEdge (M : BlowupMatching Γ N) (b : Γ.B) (i : Fin N) :
    Γ.blackEnd (M.blackEdge b i).1 = b :=
  (M.existsUnique_black b i).choose_spec.1.2.1

@[simp]
theorem fst_blackEdge (M : BlowupMatching Γ N) (b : Γ.B) (i : Fin N) :
    (M.blackEdge b i).2.1 = i :=
  (M.existsUnique_black b i).choose_spec.1.2.2

@[simp]
theorem whiteEdge_mem (M : BlowupMatching Γ N) (w : Γ.W) (j : Fin N) :
    M.whiteEdge w j ∈ M.edges :=
  (M.existsUnique_white w j).choose_spec.1.1

@[simp]
theorem whiteEnd_whiteEdge (M : BlowupMatching Γ N) (w : Γ.W) (j : Fin N) :
    Γ.whiteEnd (M.whiteEdge w j).1 = w :=
  (M.existsUnique_white w j).choose_spec.1.2.1

@[simp]
theorem snd_whiteEdge (M : BlowupMatching Γ N) (w : Γ.W) (j : Fin N) :
    (M.whiteEdge w j).2.2 = j :=
  (M.existsUnique_white w j).choose_spec.1.2.2

/-- Uniqueness characterization of `BlowupMatching.blackEdge`. -/
theorem eq_blackEdge_of_mem {M : BlowupMatching Γ N} {x : BlowupEdge Γ N} {b : Γ.B} {i : Fin N}
    (hx : x ∈ M.edges) (hb : Γ.blackEnd x.1 = b) (hi : x.2.1 = i) : x = M.blackEdge b i :=
  (M.existsUnique_black b i).choose_spec.2 x ⟨hx, hb, hi⟩

/-- Uniqueness characterization of `BlowupMatching.whiteEdge`. -/
theorem eq_whiteEdge_of_mem {M : BlowupMatching Γ N} {x : BlowupEdge Γ N} {w : Γ.W} {j : Fin N}
    (hx : x ∈ M.edges) (hw : Γ.whiteEnd x.1 = w) (hj : x.2.2 = j) : x = M.whiteEdge w j :=
  (M.existsUnique_white w j).choose_spec.2 x ⟨hx, hw, hj⟩

/-- Bijection `(Γ.B × Fin N) ≃ M.edges` indexing matched blowup edges by their black endpoints. -/
noncomputable def blackEquivEdges (M : BlowupMatching Γ N) : (Γ.B × Fin N) ≃ M.edges where
  toFun bi := ⟨M.blackEdge bi.1 bi.2, M.blackEdge_mem bi.1 bi.2⟩
  invFun x := (Γ.blackEnd x.1.1, x.1.2.1)
  left_inv bi := Prod.ext (M.blackEnd_blackEdge bi.1 bi.2) (M.fst_blackEdge bi.1 bi.2)
  right_inv x := Subtype.ext (eq_blackEdge_of_mem x.2 rfl rfl).symm

@[simp]
theorem coe_blackEquivEdges_apply (M : BlowupMatching Γ N) (bi : Γ.B × Fin N) :
    (M.blackEquivEdges bi).1 = M.blackEdge bi.1 bi.2 := by rfl

@[simp]
theorem blackEquivEdges_symm_apply (M : BlowupMatching Γ N) (x : M.edges) :
    M.blackEquivEdges.symm x = (Γ.blackEnd x.1.1, x.1.2.1) := by rfl

/-- Bijection `(Γ.B × Fin N) ≃ (Γ.W × Fin N)` induced by a blowup matching `M`. -/
noncomputable def toEquiv (M : BlowupMatching Γ N) : (Γ.B × Fin N) ≃ (Γ.W × Fin N) where
  toFun bi := (Γ.whiteEnd (M.blackEdge bi.1 bi.2).1, (M.blackEdge bi.1 bi.2).2.2)
  invFun wj := (Γ.blackEnd (M.whiteEdge wj.1 wj.2).1, (M.whiteEdge wj.1 wj.2).2.1)
  left_inv bi := by
    have h := eq_whiteEdge_of_mem (M.blackEdge_mem bi.1 bi.2) rfl rfl
    exact Prod.ext
      ((congrArg (fun z ↦ Γ.blackEnd z.1) h.symm).trans (M.blackEnd_blackEdge bi.1 bi.2))
      ((congrArg (fun z ↦ z.2.1) h.symm).trans (M.fst_blackEdge bi.1 bi.2))
  right_inv wj := by
    have h := eq_blackEdge_of_mem (M.whiteEdge_mem wj.1 wj.2) rfl rfl
    exact Prod.ext
      ((congrArg (fun z ↦ Γ.whiteEnd z.1) h.symm).trans (M.whiteEnd_whiteEdge wj.1 wj.2))
      ((congrArg (fun z ↦ z.2.2) h.symm).trans (M.snd_whiteEdge wj.1 wj.2))

@[simp]
theorem toEquiv_apply (M : BlowupMatching Γ N) (bi : Γ.B × Fin N) :
    M.toEquiv bi = (Γ.whiteEnd (M.blackEdge bi.1 bi.2).1, (M.blackEdge bi.1 bi.2).2.2) := by rfl

@[simp]
theorem toEquiv_symm_apply (M : BlowupMatching Γ N) (wj : Γ.W × Fin N) :
    M.toEquiv.symm wj =
      (Γ.blackEnd (M.whiteEdge wj.1 wj.2).1, (M.whiteEdge wj.1 wj.2).2.1) := by rfl

/-- Permutation `σ̃ ∈ Sym(ι × Fin N)` associated to `M` under base labelings `bIdx : ι ≃ Γ.B`
and `wIdx : ι ≃ Γ.W`. -/
noncomputable def matchingPerm {ι : Type*} (M : BlowupMatching Γ N)
    (bIdx : ι ≃ Γ.B) (wIdx : ι ≃ Γ.W) : Equiv.Perm (ι × Fin N) :=
  (Equiv.prodCongr bIdx (Equiv.refl (Fin N))).trans
    (M.toEquiv.trans (Equiv.prodCongr wIdx.symm (Equiv.refl (Fin N))))

@[simp]
theorem matchingPerm_apply {ι : Type*} (M : BlowupMatching Γ N)
    (bIdx : ι ≃ Γ.B) (wIdx : ι ≃ Γ.W) (p : ι × Fin N) :
    M.matchingPerm bIdx wIdx p =
      (wIdx.symm (M.toEquiv (bIdx p.1, p.2)).1, (M.toEquiv (bIdx p.1, p.2)).2) := by rfl

/-- Fiber `{(i, j) : Fin N × Fin N | (e, i, j) ∈ M.edges}` of blowup pairs matched above `e`. -/
def edgePairs (M : BlowupMatching Γ N) (e : Γ.E) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun ij ↦ (e, ij.1, ij.2) ∈ M.edges

/-- Definitional unfolding of `BlowupMatching.edgePairs`. -/
theorem edgePairs_def (M : BlowupMatching Γ N) (e : Γ.E) :
    M.edgePairs e = Finset.univ.filter fun ij ↦ (e, ij.1, ij.2) ∈ M.edges := by rfl

@[simp]
theorem mem_edgePairs {M : BlowupMatching Γ N} {e : Γ.E} {ij : Fin N × Fin N} :
    ij ∈ M.edgePairs e ↔ (e, ij.1, ij.2) ∈ M.edges := by
  simp [edgePairs]

/-- Edge multiplicity `m_e = #(M.edgePairs e)` of `M` above `e`. -/
def multiplicity (M : BlowupMatching Γ N) (e : Γ.E) : ℕ :=
  (M.edgePairs e).card

/-- Definitional unfolding of `BlowupMatching.multiplicity`. -/
theorem multiplicity_def (M : BlowupMatching Γ N) (e : Γ.E) :
    M.multiplicity e = (M.edgePairs e).card := by rfl

/-- Underlying rank-`N` multiweb of a blowup matching `M`. -/
def toMultiweb (M : BlowupMatching Γ N) : Multiweb Γ N where
  mult := M.multiplicity
  sum_black b := by
    have hcard : (Finset.univ : Finset (Fin N)).card =
        ∑ x : IncidentBlack Γ b, (Finset.univ.filter fun i : Fin N ↦
          (⟨(M.blackEdge b i).1, M.blackEnd_blackEdge b i⟩ : IncidentBlack Γ b) = x).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun i : Fin N ↦
        (⟨(M.blackEdge b i).1, M.blackEnd_blackEdge b i⟩ : IncidentBlack Γ b))
        (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_fin] at hcard
    refine Eq.trans ?_ hcard.symm
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.card_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_
    · intro ij hij
      rw [mem_edgePairs] at hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := eq_blackEdge_of_mem hij x.2 rfl
      exact Subtype.ext (congrArg Prod.fst hb.symm)
    · intro p₁ hp₁ p₂ hp₂ (hi : p₁.1 = p₂.1)
      rw [mem_edgePairs] at hp₁ hp₂
      have hb := (eq_blackEdge_of_mem hp₁ x.2 rfl).trans
        (hi ▸ (eq_blackEdge_of_mem hp₂ x.2 rfl).symm)
      exact Prod.ext hi (congrArg (fun z ↦ z.2.2) hb)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hx : (M.blackEdge b i).1 = x.1 := congrArg Subtype.val hi
      refine ⟨(i, (M.blackEdge b i).2.2), ?_, rfl⟩
      rw [mem_edgePairs, ← hx]
      convert M.blackEdge_mem b i using 1
      ext <;> simp
  sum_white w := by
    have hcard : (Finset.univ : Finset (Fin N)).card =
        ∑ x : IncidentWhite Γ w, (Finset.univ.filter fun j : Fin N ↦
          (⟨(M.whiteEdge w j).1, M.whiteEnd_whiteEdge w j⟩ : IncidentWhite Γ w) = x).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun j : Fin N ↦
        (⟨(M.whiteEdge w j).1, M.whiteEnd_whiteEdge w j⟩ : IncidentWhite Γ w))
        (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_fin] at hcard
    refine Eq.trans ?_ hcard.symm
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.card_bij (fun ij _ ↦ ij.2) ?_ ?_ ?_
    · intro ij hij
      rw [mem_edgePairs] at hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw := eq_whiteEdge_of_mem hij x.2 rfl
      exact Subtype.ext (congrArg Prod.fst hw.symm)
    · intro p₁ hp₁ p₂ hp₂ (hj : p₁.2 = p₂.2)
      rw [mem_edgePairs] at hp₁ hp₂
      have hw := (eq_whiteEdge_of_mem hp₁ x.2 rfl).trans
        (hj ▸ (eq_whiteEdge_of_mem hp₂ x.2 rfl).symm)
      exact Prod.ext (congrArg (fun z ↦ z.2.1) hw) hj
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hx : (M.whiteEdge w j).1 = x.1 := congrArg Subtype.val hj
      refine ⟨((M.whiteEdge w j).2.1, j), ?_, rfl⟩
      rw [mem_edgePairs, ← hx]
      convert M.whiteEdge_mem w j using 1
      ext <;> simp

@[simp]
theorem toMultiweb_mult (M : BlowupMatching Γ N) :
    M.toMultiweb.mult = M.multiplicity := by rfl

/-- Product of connection matrix entries `∏_{(e, i, j) ∈ M} (Φ e)_{i, j}` along a blowup
matching `M`. -/
def connectionWeight {R : Type v} [CommSemiring R] (M : BlowupMatching Γ N)
    (Φ : GraphConnection Γ N R) : R :=
  ∏ x ∈ M.edges, Φ x.1 x.2.1 x.2.2

/-- Definitional unfolding of `BlowupMatching.connectionWeight`. -/
theorem connectionWeight_def {R : Type v} [CommSemiring R] (M : BlowupMatching Γ N)
    (Φ : GraphConnection Γ N R) :
    M.connectionWeight Φ = ∏ x ∈ M.edges, Φ x.1 x.2.1 x.2.2 := by rfl

/-- Number of **edge inversions** `σ_e` (Eq. (12)) of `M` above edge `e : Γ.E`: pairs
`((i₁, j₁), (i₂, j₂))` in `M.edgePairs e` with `i₁ < i₂` and `j₂ < j₁`. -/
def edgeInversions (M : BlowupMatching Γ N) (e : Γ.E) : ℕ :=
  ((M.edgePairs e ×ˢ M.edgePairs e).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.2 < p.1.2).card

/-- Definitional unfolding of `BlowupMatching.edgeInversions`. -/
theorem edgeInversions_def (M : BlowupMatching Γ N) (e : Γ.E) :
    M.edgeInversions e =
      ((M.edgePairs e ×ˢ M.edgePairs e).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.2 < p.1.2).card :=
  by rfl

/-- Black indices `{i : Fin N | ∃ j, (e, i, j) ∈ M}` matched above `e`. -/
def blackIndicesAbove (M : BlowupMatching Γ N) (e : Γ.E) : Finset (Fin N) :=
  (M.edgePairs e).image Prod.fst

/-- Definitional unfolding of `BlowupMatching.blackIndicesAbove`. -/
theorem blackIndicesAbove_def (M : BlowupMatching Γ N) (e : Γ.E) :
    M.blackIndicesAbove e = (M.edgePairs e).image Prod.fst := by rfl

/-- White indices `{j : Fin N | ∃ i, (e, i, j) ∈ M}` matched above `e`. -/
def whiteIndicesAbove (M : BlowupMatching Γ N) (e : Γ.E) : Finset (Fin N) :=
  (M.edgePairs e).image Prod.snd

/-- Definitional unfolding of `BlowupMatching.whiteIndicesAbove`. -/
theorem whiteIndicesAbove_def (M : BlowupMatching Γ N) (e : Γ.E) :
    M.whiteIndicesAbove e = (M.edgePairs e).image Prod.snd := by rfl

/-- Cardinality of `blackIndicesAbove` equals `M.multiplicity e`. -/
theorem card_blackIndicesAbove (M : BlowupMatching Γ N) (e : Γ.E) :
    (M.blackIndicesAbove e).card = M.multiplicity e := by
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ (hi : p₁.1 = p₂.1) ↦ ?_
  have hp₁' : (e, p₁.1, p₁.2) ∈ M.edges := mem_edgePairs.mp hp₁
  have hp₂' : (e, p₂.1, p₂.2) ∈ M.edges := mem_edgePairs.mp hp₂
  have h := (eq_blackEdge_of_mem hp₁' rfl rfl).trans (hi ▸ (eq_blackEdge_of_mem hp₂' rfl rfl).symm)
  exact Prod.ext hi (congrArg (fun z ↦ z.2.2) h)

/-- Cardinality of `whiteIndicesAbove` equals `M.multiplicity e`. -/
theorem card_whiteIndicesAbove (M : BlowupMatching Γ N) (e : Γ.E) :
    (M.whiteIndicesAbove e).card = M.multiplicity e := by
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ (hj : p₁.2 = p₂.2) ↦ ?_
  have hp₁' : (e, p₁.1, p₁.2) ∈ M.edges := mem_edgePairs.mp hp₁
  have hp₂' : (e, p₂.1, p₂.2) ∈ M.edges := mem_edgePairs.mp hp₂
  have h := (eq_whiteEdge_of_mem hp₁' rfl rfl).trans (hj ▸ (eq_whiteEdge_of_mem hp₂' rfl rfl).symm)
  exact Prod.ext (congrArg (fun z ↦ z.2.1) h) hj

/-- Bijection between `blackIndicesAbove` and `whiteIndicesAbove` induced by `M` above `e`. -/
noncomputable def indicesAboveEquiv (M : BlowupMatching Γ N) (e : Γ.E) :
    M.blackIndicesAbove e ≃ M.whiteIndicesAbove e where
  toFun i := ⟨(M.blackEdge (Γ.blackEnd e) i.1).2.2, by
    obtain ⟨p, hp, hi⟩ := Finset.mem_image.mp i.2
    have hm : (e, p.1, p.2) ∈ M.edges := mem_edgePairs.mp hp
    have hb := eq_blackEdge_of_mem hm rfl hi
    exact Finset.mem_image.mpr ⟨p, hp, congrArg (fun z ↦ z.2.2) hb⟩⟩
  invFun j := ⟨(M.whiteEdge (Γ.whiteEnd e) j.1).2.1, by
    obtain ⟨p, hp, hj⟩ := Finset.mem_image.mp j.2
    have hm : (e, p.1, p.2) ∈ M.edges := mem_edgePairs.mp hp
    have hw := eq_whiteEdge_of_mem hm rfl hj
    exact Finset.mem_image.mpr ⟨p, hp, congrArg (fun z ↦ z.2.1) hw⟩⟩
  left_inv i := Subtype.ext <| by
    obtain ⟨p, hp, hi⟩ := Finset.mem_image.mp i.2
    have hm : (e, p.1, p.2) ∈ M.edges := mem_edgePairs.mp hp
    have hb := eq_blackEdge_of_mem hm rfl hi
    have hw := eq_whiteEdge_of_mem hm rfl (congrArg (fun z ↦ z.2.2) hb)
    exact (congrArg (fun z ↦ z.2.1) hw.symm).trans hi
  right_inv j := Subtype.ext <| by
    obtain ⟨p, hp, hj⟩ := Finset.mem_image.mp j.2
    have hm : (e, p.1, p.2) ∈ M.edges := mem_edgePairs.mp hp
    have hw := eq_whiteEdge_of_mem hm rfl hj
    have hb := eq_blackEdge_of_mem hm rfl (congrArg (fun z ↦ z.2.1) hw)
    exact (congrArg (fun z ↦ z.2.2) hb.symm).trans hj

@[simp]
theorem coe_indicesAboveEquiv_apply (M : BlowupMatching Γ N) (e : Γ.E)
    (i : M.blackIndicesAbove e) :
    (M.indicesAboveEquiv e i).1 = (M.blackEdge (Γ.blackEnd e) i.1).2.2 := by rfl

@[simp]
theorem coe_indicesAboveEquiv_symm_apply (M : BlowupMatching Γ N) (e : Γ.E)
    (j : M.whiteIndicesAbove e) :
    ((M.indicesAboveEquiv e).symm j).1 = (M.whiteEdge (Γ.whiteEnd e) j.1).2.1 := by rfl

/-- Order-normalized **edge permutation** `σ_e ∈ Sym(Fin m_e)` (Eq. (12)) comparing the sorted
black indices and sorted white indices matched above `e`. -/
noncomputable def sigmaEdgePerm (M : BlowupMatching Γ N) (e : Γ.E) :
    Equiv.Perm (Fin (M.multiplicity e)) :=
  ((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)).toEquiv.trans
    ((M.indicesAboveEquiv e).trans
      ((M.whiteIndicesAbove e).orderIsoOfFin (M.card_whiteIndicesAbove e)).toEquiv.symm)

/-- Definitional unfolding of `BlowupMatching.sigmaEdgePerm`. -/
theorem sigmaEdgePerm_def (M : BlowupMatching Γ N) (e : Γ.E) :
    M.sigmaEdgePerm e =
      ((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)).toEquiv.trans
        ((M.indicesAboveEquiv e).trans
          ((M.whiteIndicesAbove e).orderIsoOfFin (M.card_whiteIndicesAbove e)).toEquiv.symm) :=
  by rfl

/-- Sign of `sigmaEdgePerm` equals `(-1) ^ M.edgeInversions e` (Eq. (12)). -/
theorem sign_sigmaEdgePerm (M : BlowupMatching Γ N) (e : Γ.E) :
    Equiv.Perm.sign (M.sigmaEdgePerm e) = (-1 : ℤˣ) ^ M.edgeInversions e := by
  rw [perm_sign_eq_pow_inversions]
  congr 1
  let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
  let isoW := (M.whiteIndicesAbove e).orderIsoOfFin (M.card_whiteIndicesAbove e)
  let pairOf : Fin (M.multiplicity e) → Fin N × Fin N :=
    fun r ↦ ((isoB r).1, (M.indicesAboveEquiv e (isoB r)).1)
  have hmem : ∀ r, pairOf r ∈ M.edgePairs e := fun r ↦ by
    obtain ⟨p, hp, hi⟩ := Finset.mem_image.mp (isoB r).2
    have hm : (e, p.1, p.2) ∈ M.edges := mem_edgePairs.mp hp
    have hb := eq_blackEdge_of_mem hm rfl hi
    have hj : (M.indicesAboveEquiv e (isoB r)).1 = p.2 := congrArg (fun z ↦ z.2.2) hb.symm
    change ((isoB r).1, (M.indicesAboveEquiv e (isoB r)).1) ∈ M.edgePairs e
    rw [← hi, hj]
    exact hp
  have hinj : Function.Injective pairOf := fun r₁ r₂ h ↦
    isoB.injective (Subtype.ext (congrArg Prod.fst h))
  have hisoW : ∀ r, (isoW (M.sigmaEdgePerm e r)).1 = (pairOf r).2 := fun r ↦ by
    change (isoW (isoW.symm (M.indicesAboveEquiv e (isoB r)))).1 = _
    rw [isoW.apply_symm_apply]
  refine Finset.card_bij (fun p _ ↦ (pairOf p.1, pairOf p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hrlt, hσlt⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem p.1, hmem p.2⟩, ?_, ?_⟩
    · exact Subtype.coe_lt_coe.mpr (isoB.strictMono hrlt)
    · rw [← hisoW p.2, ← hisoW p.1]
      exact Subtype.coe_lt_coe.mpr (isoW.strictMono hσlt)
  · intro p₁ _ p₂ _ h
    injection h with h₁ h₂
    exact Prod.ext (hinj h₁) (hinj h₂)
  · intro q hq
    obtain ⟨hqmem, hi, hj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hqmem
    let b₁ : M.blackIndicesAbove e := ⟨q.1.1, Finset.mem_image_of_mem Prod.fst hq₁⟩
    let b₂ : M.blackIndicesAbove e := ⟨q.2.1, Finset.mem_image_of_mem Prod.fst hq₂⟩
    let r₁ := isoB.symm b₁
    let r₂ := isoB.symm b₂
    have hpair : ∀ (x : Fin N × Fin N) (hx : x ∈ M.edgePairs e),
        pairOf (isoB.symm ⟨x.1, Finset.mem_image_of_mem Prod.fst hx⟩) = x := fun x hx ↦ by
      have hb_eq : isoB (isoB.symm ⟨x.1, Finset.mem_image_of_mem Prod.fst hx⟩) =
          ⟨x.1, Finset.mem_image_of_mem Prod.fst hx⟩ := isoB.apply_symm_apply _
      have hm : (e, x.1, x.2) ∈ M.edges := mem_edgePairs.mp hx
      have hbe := eq_blackEdge_of_mem hm rfl rfl
      refine Prod.ext (congrArg Subtype.val hb_eq) ?_
      change (M.indicesAboveEquiv e _).1 = x.2
      rw [hb_eq]
      exact congrArg (fun z ↦ z.2.2) hbe.symm
    have hp₁ : pairOf r₁ = q.1 := hpair q.1 hq₁
    have hp₂ : pairOf r₂ = q.2 := hpair q.2 hq₂
    refine ⟨(r₁, r₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_, ?_⟩,
      Prod.ext hp₁ hp₂⟩
    · refine isoB.lt_iff_lt.mp ?_
      change (isoB r₁).1 < (isoB r₂).1
      rw [show (isoB r₁).1 = (pairOf r₁).1 from rfl,
        show (isoB r₂).1 = (pairOf r₂).1 from rfl, hp₁, hp₂]
      exact hi
    · refine isoW.lt_iff_lt.mp ?_
      change (isoW (M.sigmaEdgePerm e r₂)).1 < (isoW (M.sigmaEdgePerm e r₁)).1
      rw [hisoW r₂, hisoW r₁, hp₂, hp₁]
      exact hj

/-- Ciliation slot `k ∈ Fin (Γ.blackDegree b)` of the edge matched to `(b, i)` under `cil`. -/
noncomputable def blackSlot (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) (i : Fin N) :
    Fin (Γ.blackDegree b) :=
  (cil.blackOrder b).symm ⟨(M.blackEdge b i).1, M.blackEnd_blackEdge b i⟩

/-- Definitional unfolding of `BlowupMatching.blackSlot`. -/
theorem blackSlot_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) (i : Fin N) :
    M.blackSlot cil b i =
      (cil.blackOrder b).symm ⟨(M.blackEdge b i).1, M.blackEnd_blackEdge b i⟩ := by rfl

/-- Ciliation slot `k ∈ Fin (Γ.whiteDegree w)` of the edge matched to `(w, j)` under `cil`. -/
noncomputable def whiteSlot (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) (j : Fin N) :
    Fin (Γ.whiteDegree w) :=
  (cil.whiteOrder w).symm ⟨(M.whiteEdge w j).1, M.whiteEnd_whiteEdge w j⟩

/-- Definitional unfolding of `BlowupMatching.whiteSlot`. -/
theorem whiteSlot_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) (j : Fin N) :
    M.whiteSlot cil w j =
      (cil.whiteOrder w).symm ⟨(M.whiteEdge w j).1, M.whiteEnd_whiteEdge w j⟩ := by rfl

private noncomputable def lexSortPerm {d N : ℕ} (slot : Fin N → Fin d) : Equiv.Perm (Fin N) := by
  let key : Fin N → Fin d ×ₗ Fin N := fun i ↦ toLex (slot i, i)
  have hinj : Function.Injective key := fun i₁ i₂ h ↦ congrArg (fun p ↦ (ofLex p).2) h
  let S : Finset (Fin d ×ₗ Fin N) := Finset.univ.image key
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let iso : Fin N ≃o S := S.orderIsoOfFin hcard
  let keyEquiv : Fin N ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩)
    ⟨fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
      exact ⟨i, Subtype.ext hi⟩⟩
  exact iso.toEquiv.trans keyEquiv.symm

private theorem lexSortPerm_strictMono {d N : ℕ} (slot : Fin N → Fin d) :
    StrictMono fun r : Fin N ↦ toLex (slot (lexSortPerm slot r), lexSortPerm slot r) := by
  intro r₁ r₂ hr
  dsimp [lexSortPerm]
  set key : Fin N → Fin d ×ₗ Fin N := fun i ↦ toLex (slot i, i)
  have hinj : Function.Injective key := fun i₁ i₂ h ↦ congrArg (fun p ↦ (ofLex p).2) h
  set S : Finset (Fin d ×ₗ Fin N) := Finset.univ.image key
  have hcard : S.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let iso : Fin N ≃o S := S.orderIsoOfFin hcard
  let keyEquiv : Fin N ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩)
    ⟨fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hval : ∀ r : Fin N, key (keyEquiv.symm (iso r)) = (iso r).1 := fun r ↦
    congrArg Subtype.val (keyEquiv.apply_symm_apply (iso r))
  change key (keyEquiv.symm (iso r₁)) < key (keyEquiv.symm (iso r₂))
  rw [hval r₁, hval r₂]
  exact iso.strictMono hr

private theorem sign_lexSortPerm {d N : ℕ} (slot : Fin N → Fin d) :
    Equiv.Perm.sign (lexSortPerm slot) = (-1 : ℤˣ) ^
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ slot p.2 < slot p.1).card := by
  have hmono := lexSortPerm_strictMono slot
  set σ := lexSortPerm slot
  rw [perm_sign_eq_pow_inversions]
  congr 1
  refine Finset.card_bij (fun p _ ↦ (σ p.2, σ p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hrlt, hσlt⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hσlt, ?_⟩
    rcases (Prod.Lex.lt_iff.mp (hmono hrlt)) with hslot | ⟨_, hidx⟩
    · exact hslot
    · exact absurd hidx (asymm hσlt)
  · intro p₁ _ p₂ _ h
    injection h with h₂ h₁
    exact Prod.ext (σ.injective h₁) (σ.injective h₂)
  · intro q hq
    obtain ⟨_, hqlt, hslot⟩ := Finset.mem_filter.mp hq
    refine ⟨(σ.symm q.2, σ.symm q.1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_, ?_⟩,
      Prod.ext (σ.apply_symm_apply q.1) (σ.apply_symm_apply q.2)⟩
    · refine hmono.lt_iff_lt.mp ?_
      change toLex (slot (σ (σ.symm q.2)), σ (σ.symm q.2)) <
        toLex (slot (σ (σ.symm q.1)), σ (σ.symm q.1))
      rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact Prod.Lex.lt_iff.mpr (Or.inl hslot)
    · rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact hqlt

/-- **Black vertex permutation** `σ_b ∈ Sym(Fin N)` (Eq. (13)) listing the blowup indices `i` at `b`
grouped by ciliation order `e₁(b), …, e_{d(b)}(b)` and in increasing order of `i` within each
edge. -/
noncomputable def sigmaBlackPerm (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) :
    Equiv.Perm (Fin N) :=
  lexSortPerm (M.blackSlot cil b)

/-- **White vertex permutation** `σ_w ∈ Sym(Fin N)` (Eq. (13)) listing the blowup indices `j` at `w`
grouped by ciliation order `e₁(w), …, e_{d(w)}(w)` and in increasing order of `j` within each
edge. -/
noncomputable def sigmaWhitePerm (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) :
    Equiv.Perm (Fin N) :=
  lexSortPerm (M.whiteSlot cil w)

/-- Characterization of the lexicographic order of `sigmaBlackPerm`: for `r₁ < r₂`, either
`blackSlot` strictly increases or `blackSlot` is equal and the index strictly increases. -/
theorem sigmaBlackPerm_strictMono (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) :
    StrictMono fun r : Fin N ↦
      toLex (M.blackSlot cil b (M.sigmaBlackPerm cil b r), M.sigmaBlackPerm cil b r) :=
  lexSortPerm_strictMono (M.blackSlot cil b)

/-- Characterization of the lexicographic order of `sigmaWhitePerm`: for `r₁ < r₂`, either
`whiteSlot` strictly increases or `whiteSlot` is equal and the index strictly increases. -/
theorem sigmaWhitePerm_strictMono (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) :
    StrictMono fun r : Fin N ↦
      toLex (M.whiteSlot cil w (M.sigmaWhitePerm cil w r), M.sigmaWhitePerm cil w r) :=
  lexSortPerm_strictMono (M.whiteSlot cil w)

/-- Number of **black vertex inversions** of `M` at `b`: pairs `(i₁, i₂)` with `i₁ < i₂` and
`blackSlot i₂ < blackSlot i₁`. -/
noncomputable def blackVertexInversions (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) :
    ℕ :=
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
    p.1 < p.2 ∧ M.blackSlot cil b p.2 < M.blackSlot cil b p.1).card

/-- Definitional unfolding of `BlowupMatching.blackVertexInversions`. -/
theorem blackVertexInversions_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) :
    M.blackVertexInversions cil b =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ M.blackSlot cil b p.2 < M.blackSlot cil b p.1).card := by rfl

/-- Number of **white vertex inversions** of `M` at `w`: pairs `(j₁, j₂)` with `j₁ < j₂` and
`whiteSlot j₂ < whiteSlot j₁`. -/
noncomputable def whiteVertexInversions (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) :
    ℕ :=
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
    p.1 < p.2 ∧ M.whiteSlot cil w p.2 < M.whiteSlot cil w p.1).card

/-- Definitional unfolding of `BlowupMatching.whiteVertexInversions`. -/
theorem whiteVertexInversions_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) :
    M.whiteVertexInversions cil w =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ M.whiteSlot cil w p.2 < M.whiteSlot cil w p.1).card := by rfl

/-- Sign of `sigmaBlackPerm` equals `(-1) ^ M.blackVertexInversions cil b` (Eq. (13)). -/
theorem sign_sigmaBlackPerm (M : BlowupMatching Γ N) (cil : Ciliation Γ) (b : Γ.B) :
    Equiv.Perm.sign (M.sigmaBlackPerm cil b) = (-1 : ℤˣ) ^ M.blackVertexInversions cil b :=
  sign_lexSortPerm (M.blackSlot cil b)

/-- Sign of `sigmaWhitePerm` equals `(-1) ^ M.whiteVertexInversions cil w` (Eq. (13)). -/
theorem sign_sigmaWhitePerm (M : BlowupMatching Γ N) (cil : Ciliation Γ) (w : Γ.W) :
    Equiv.Perm.sign (M.sigmaWhitePerm cil w) = (-1 : ℤˣ) ^ M.whiteVertexInversions cil w :=
  sign_lexSortPerm (M.whiteSlot cil w)

/-- Total inversion count `∑_e inv(σ_e) + ∑_b inv(σ_b) + ∑_w inv(σ_w)` of a blowup matching `M`
with respect to `cil`. -/
noncomputable def totalInversions (M : BlowupMatching Γ N) (cil : Ciliation Γ) : ℕ :=
  (∑ e : Γ.E, M.edgeInversions e) +
    (∑ b : Γ.B, M.blackVertexInversions cil b) +
    (∑ w : Γ.W, M.whiteVertexInversions cil w)

/-- Definitional unfolding of `BlowupMatching.totalInversions`. -/
theorem totalInversions_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) :
    M.totalInversions cil =
      (∑ e : Γ.E, M.edgeInversions e) +
        (∑ b : Γ.B, M.blackVertexInversions cil b) +
        (∑ w : Γ.W, M.whiteVertexInversions cil w) := by rfl

/-- Multiweb blowup sign factor `(-1)^r = (∏_e sgn(σ_e)) (∏_b sgn(σ_b)) (∏_w sgn(σ_w)) ∈ ℤˣ`
from Eq. (11). -/
noncomputable def blowupSignUnits (M : BlowupMatching Γ N) (cil : Ciliation Γ) : ℤˣ :=
  (∏ e : Γ.E, Equiv.Perm.sign (M.sigmaEdgePerm e)) *
    (∏ b : Γ.B, Equiv.Perm.sign (M.sigmaBlackPerm cil b)) *
    (∏ w : Γ.W, Equiv.Perm.sign (M.sigmaWhitePerm cil w))

/-- Definitional unfolding of `BlowupMatching.blowupSignUnits`. -/
theorem blowupSignUnits_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) :
    M.blowupSignUnits cil =
      (∏ e : Γ.E, Equiv.Perm.sign (M.sigmaEdgePerm e)) *
        (∏ b : Γ.B, Equiv.Perm.sign (M.sigmaBlackPerm cil b)) *
        (∏ w : Γ.W, Equiv.Perm.sign (M.sigmaWhitePerm cil w)) := by rfl

/-- Integer-valued multiweb blowup sign `(-1)^r ∈ {-1, 1}` from Eq. (11). -/
noncomputable def blowupSign (M : BlowupMatching Γ N) (cil : Ciliation Γ) : ℤ :=
  (M.blowupSignUnits cil : ℤ)

/-- Definitional unfolding of `BlowupMatching.blowupSign`. -/
theorem blowupSign_def (M : BlowupMatching Γ N) (cil : Ciliation Γ) :
    M.blowupSign cil = (M.blowupSignUnits cil : ℤ) := by rfl

/-- `blowupSignUnits` equals `(-1) ^ M.totalInversions cil`. -/
theorem blowupSignUnits_eq_neg_one_pow (M : BlowupMatching Γ N) (cil : Ciliation Γ) :
    M.blowupSignUnits cil = (-1 : ℤˣ) ^ M.totalInversions cil := by
  simp only [blowupSignUnits, totalInversions, sign_sigmaEdgePerm M, sign_sigmaBlackPerm M cil,
    sign_sigmaWhitePerm M cil, Finset.prod_pow_eq_pow_sum, pow_add]

/-- `blowupSign` equals `(-1 : ℤ) ^ M.totalInversions cil`. -/
theorem blowupSign_eq_neg_one_pow (M : BlowupMatching Γ N) (cil : Ciliation Γ) :
    M.blowupSign cil = (-1 : ℤ) ^ M.totalInversions cil := by
  simp [blowupSign, blowupSignUnits_eq_neg_one_pow M cil]

end BlowupMatching

/-! ### 4. Canonical Lift of a Reference Dimer Cover -/

/-- Canonical **lift** `ℛ̃` of a reference dimer cover `ℛ` of `Γ` to the rank-`N` blowup graph,
matching `(b, i)` to `(w, i)` for every `(b, w) ∈ ℛ` and `i : Fin N`. -/
def DimerCover.liftBlowup {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ) (N : ℕ) :
    BlowupMatching Γ N where
  edges := R.edges.biUnion fun e ↦ Finset.univ.map
    ⟨fun i : Fin N ↦ (e, i, i), fun _ _ h ↦ by injection h with _ h'; injection h'⟩
  existsUnique_black b i := by
    refine ⟨((R.blackEdge b).1, i, i), ?_, ?_⟩
    · refine ⟨Finset.mem_biUnion.mpr ⟨(R.blackEdge b).1, R.blackEdge_mem b, ?_⟩,
        (R.blackEdge b).2, rfl⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · rintro ⟨e, i', j'⟩ ⟨hmem, hb, rfl⟩
      obtain ⟨e₀, he₀, hmap⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmap
      injection hk with he hpair
      injection hpair with hi hj
      subst he hi hj
      rw [R.eq_blackEdge_of_mem he₀ hb]
  existsUnique_white w j := by
    refine ⟨((R.whiteEdge w).1, j, j), ?_, ?_⟩
    · refine ⟨Finset.mem_biUnion.mpr ⟨(R.whiteEdge w).1, R.whiteEdge_mem w, ?_⟩,
        (R.whiteEdge w).2, rfl⟩
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    · rintro ⟨e, i', j'⟩ ⟨hmem, hw, rfl⟩
      obtain ⟨e₀, he₀, hmap⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmap
      injection hk with he hpair
      injection hpair with hi hj
      subst he hi hj
      rw [R.eq_whiteEdge_of_mem he₀ hw]

@[simp]
theorem DimerCover.mem_liftBlowup_edges {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ) (N : ℕ)
    {x : BlowupEdge Γ N} :
    x ∈ (R.liftBlowup N).edges ↔ x.1 ∈ R.edges ∧ x.2.1 = x.2.2 := by
  rcases x with ⟨e, i, j⟩
  simp only [DimerCover.liftBlowup, Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e₀, he₀, k, hk⟩
    injection hk with he hpair
    injection hpair with hi hj
    subst he hi hj
    exact ⟨he₀, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨e, he, i, rfl⟩

@[simp]
theorem DimerCover.blackEdge_liftBlowup {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ) (N : ℕ)
    (b : Γ.B) (i : Fin N) :
    (R.liftBlowup N).blackEdge b i = ((R.blackEdge b).1, i, i) :=
  (BlowupMatching.eq_blackEdge_of_mem (M := R.liftBlowup N) (x := ((R.blackEdge b).1, i, i))
    ((R.mem_liftBlowup_edges N).mpr ⟨R.blackEdge_mem b, rfl⟩) (R.blackEdge b).2 rfl).symm

@[simp]
theorem DimerCover.whiteEdge_liftBlowup {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ) (N : ℕ)
    (w : Γ.W) (j : Fin N) :
    (R.liftBlowup N).whiteEdge w j = ((R.whiteEdge w).1, j, j) :=
  (BlowupMatching.eq_whiteEdge_of_mem (M := R.liftBlowup N) (x := ((R.whiteEdge w).1, j, j))
    ((R.mem_liftBlowup_edges N).mpr ⟨R.whiteEdge_mem w, rfl⟩) (R.whiteEdge w).2 rfl).symm

@[simp]
theorem DimerCover.totalInversions_liftBlowup {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (N : ℕ) (cil : Ciliation Γ) :
    (R.liftBlowup N).totalInversions cil = 0 := by
  simp only [BlowupMatching.totalInversions, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff,
    Finset.mem_univ, forall_true_left]
  refine ⟨⟨fun e ↦ ?_, fun b ↦ ?_⟩, fun w ↦ ?_⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p hp ↦ ?_)
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ := ((R.mem_liftBlowup_edges N).mp (BlowupMatching.mem_edgePairs.mp hp₁)).2
    have h₂ := ((R.mem_liftBlowup_edges N).mp (BlowupMatching.mem_edgePairs.mp hp₂)).2
    rintro ⟨hlt, hgt⟩
    rw [← h₁, ← h₂] at hgt
    exact asymm hlt hgt
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ ?_)
    rintro ⟨_, hslot⟩
    simp only [BlowupMatching.blackSlot, DimerCover.blackEdge_liftBlowup, lt_self_iff_false]
      at hslot
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ ?_)
    rintro ⟨_, hslot⟩
    simp only [BlowupMatching.whiteSlot, DimerCover.whiteEdge_liftBlowup, lt_self_iff_false]
      at hslot

@[simp]
theorem DimerCover.blowupSignUnits_liftBlowup {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (N : ℕ) (cil : Ciliation Γ) :
    (R.liftBlowup N).blowupSignUnits cil = 1 := by
  rw [BlowupMatching.blowupSignUnits_eq_neg_one_pow (R.liftBlowup N) cil,
    R.totalInversions_liftBlowup, pow_zero]

@[simp]
theorem DimerCover.blowupSign_liftBlowup {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (N : ℕ) (cil : Ciliation Γ) :
    (R.liftBlowup N).blowupSign cil = 1 := by
  rw [BlowupMatching.blowupSign_eq_neg_one_pow (R.liftBlowup N) cil,
    R.totalInversions_liftBlowup, pow_zero]

end MultiwebsAndBlowup

end Papers.arxiv_2408_12066
end
