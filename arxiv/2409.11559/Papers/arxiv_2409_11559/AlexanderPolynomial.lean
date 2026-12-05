module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v3, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Papers.arxiv_2409_11559.CyclotomicSubgroup
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.ENSplitting
public import Papers.arxiv_2409_11559.PositiveENSplitting
public import Papers.arxiv_2409_11559.PositiveTrees

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Basic
import Papers.arxiv_2409_11559.Simplifications

/-!
# Alexander Polynomial of a Positive Decorated Tree

This module formalizes the Alexander polynomial $\Delta(\mathcal{T})$ and its auxiliary rational
functions $\Delta'(\mathcal{T})$, $\Delta''(\mathcal{T})$, and $\mathscr{Q}(\mathcal{T})$
(Definition 5.13), their absolute-multiplicity counterparts for weakly positive trees, the
Eisenbud--Neumann splitting formulas and sharp positivity conditions for Lemma 5.15(c, d) with a
refutation of the literal unconditioned statement on `counterexample515`, and Theorem 5.16
($\Delta, \Delta', \Delta'', \mathscr{Q}, p \in \mathscr{M}_{\mathrm{pol}}$, factorizations, and
exact degree formulas) under standard Lean axioms (`arXiv:2409.11559v3`).

## Main declarations

* `alexRat`, `alexPrimeRat`, `alexDoublePrimeRat`, `alexQRat`, `absAlexRat`,
  `absAlexDoublePrimeRat`, `absAlexQRat`: Definition 5.13 rational functions.
* `absAlexDoublePrimeRat_enSplitEdge`, `absAlexQRat_enSplitEdge`,
  `IsPositive.alexDoublePrimeRat_enSplitEdge`, `IsPositive.alexQRat_enSplitEdge`,
  `enSplitLeft_counterexample515_alexDoublePrimeRat`, `enSplitLeft_counterexample515_alexQRat`,
  `lemma_5_15_c_literal_false`, `lemma_5_15_d_literal_false`: Lemma 5.15(c, d) and literal
  refutation.
* `IsWeaklyPositive.absAlexQRat_mem_MPolRatFunc`, `IsPositive.alexRat_mem_MPolRatFunc`,
  `alexRat_intDegree`, `alexPrimeRat_intDegree`, `alexDoublePrimeRat_intDegree`, `theorem_5_16`:
  Theorem 5.16.

## Formalization notes

* Lemma 5.15(c, d) (`articleChap1_v3.tex:4064-4219`, `arXiv:2409.11559v3`): applying $\Delta''$
  and $\mathscr{Q}$ (with signed exponent $N_x$) to `counterexample515.enSplitLeft
  counterexample515_adj` gives $-t$ rather than $1$, refuting unconditioned Lemma 5.15(c, d)
  (`lemma_5_15_c_literal_false`, `lemma_5_15_d_literal_false`). Using $|N_x|$ holds unconditionally
  for weakly positive trees, and the literal identities hold under $p(v_i, e) = 0 \implies
  p(v_{3-i}, e) > 0$.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

open Polynomial

section Helpers

private theorem cyclotomicBaseRat_eq (n : ℕ) :
    cyclotomicBaseRat n = (RatFunc.X : RatFunc ℚ) ^ n - 1 := by
  rw [cyclotomicBaseRat_def, cyclotomicBase_def, map_sub, map_pow, map_one, RatFunc.algebraMap_X]

private theorem ratFunc_X_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  simpa [cyclotomicBaseRat_eq] using cyclotomicBaseRat_ne_zero Nat.one_pos

private theorem ratFunc_X_inv_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ)⁻¹ - 1 ≠ 0 :=
  fun h ↦ ratFunc_X_sub_one_ne_zero <| sub_eq_zero.mpr <|
    inv_inj.mp ((sub_eq_zero.mp h).trans inv_one.symm)

private theorem ratFunc_X_sub_one_mul_inv_sub_one_inv :
    ((RatFunc.X : RatFunc ℚ) - 1) * ((RatFunc.X : RatFunc ℚ)⁻¹ - 1)⁻¹ = -RatFunc.X := by
  have heq : (RatFunc.X : RatFunc ℚ) - 1 = (-RatFunc.X) * ((RatFunc.X : RatFunc ℚ)⁻¹ - 1) := by
    field_simp [RatFunc.X_ne_zero]; ring
  rw [heq, mul_assoc, mul_inv_cancel₀ ratFunc_X_inv_sub_one_ne_zero, mul_one]

private theorem intDegree_cyclotomicBaseRat (n : ℕ) :
    (cyclotomicBaseRat n).intDegree = (n : ℤ) := by
  rw [cyclotomicBaseRat_def, RatFunc.intDegree_polynomial, cyclotomicBase_natDegree]

private theorem intDegree_pow_of_ne_zero {x : RatFunc ℚ} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero k hx) hx, ih]; push_cast; ring

private theorem intDegree_zpow_of_ne_zero {x : RatFunc ℚ} (hx : x ≠ 0) (k : ℤ) :
    (x ^ k).intDegree = k * x.intDegree := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, intDegree_pow_of_ne_zero hx n]
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, RatFunc.intDegree_inv, ← Nat.cast_succ, zpow_natCast,
      intDegree_pow_of_ne_zero hx (n + 1)]; push_cast; ring

private theorem intDegree_prod_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).intDegree = ∑ i ∈ s, (f i).intDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, RatFunc.intDegree_mul
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

end Helpers

/-! ### Definition 5.13: Alexander polynomial and auxiliary rational functions -/

section Def513

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The Alexander rational function
$\Delta(\mathcal{T}) = (t^{\omega(\mathcal{T})} - 1) \prod_{v \in \mathcal{V} \cup \mathcal{A}_0}
(t^{N_v} - 1)^{\delta_v - 2}$ in $\mathbb{Q}(t)$. -/
noncomputable def alexRat (T : DecoratedTree V A) : RatFunc ℚ := (RatFunc.X ^ T.omega - 1) *
  ∏ v ∈ T.zeroCells, ((RatFunc.X : RatFunc ℚ) ^ (T.mult v) - 1) ^ ((T.valency v : ℤ) - 2)

theorem alexRat_def (T : DecoratedTree V A) : T.alexRat = (RatFunc.X ^ T.omega - 1) *
    ∏ v ∈ T.zeroCells, ((RatFunc.X : RatFunc ℚ) ^ (T.mult v) - 1) ^ ((T.valency v : ℤ) - 2) := by
  rfl

/-- The prime Alexander rational function $\Delta'(\mathcal{T}) = (t^{\omega(\mathcal{T})} - 1)^{-1}
\prod_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0} (t^{F(\alpha)} - 1)$ in $\mathbb{Q}(t)$. -/
noncomputable def alexPrimeRat (T : DecoratedTree V A) : RatFunc ℚ :=
  (RatFunc.X ^ T.omega - 1)⁻¹ * ∏ α ∈ T.nonZeroArrows, ((RatFunc.X : RatFunc ℚ) ^ T.arrowF α - 1)

theorem alexPrimeRat_def (T : DecoratedTree V A) : T.alexPrimeRat = (RatFunc.X ^ T.omega - 1)⁻¹ *
    ∏ α ∈ T.nonZeroArrows, ((RatFunc.X : RatFunc ℚ) ^ T.arrowF α - 1) := by rfl

/-- The quotient $\Delta''(\mathcal{T}) = \Delta(\mathcal{T}) / \Delta'(\mathcal{T})$
in $\mathbb{Q}(t)$. -/
noncomputable def alexDoublePrimeRat (T : DecoratedTree V A) : RatFunc ℚ :=
    T.alexRat / T.alexPrimeRat

theorem alexDoublePrimeRat_def (T : DecoratedTree V A) :
    T.alexDoublePrimeRat = T.alexRat / T.alexPrimeRat := by rfl

/-- The quotient $\mathscr{Q}(\mathcal{T}) = \Delta''(\mathcal{T}) / p(\mathcal{T})^2$
in $\mathbb{Q}(t)$. -/
noncomputable def alexQRat (T : DecoratedTree V A) : RatFunc ℚ := T.alexDoublePrimeRat / T.pRat ^ 2

theorem alexQRat_def (T : DecoratedTree V A) :
    T.alexQRat = T.alexDoublePrimeRat / T.pRat ^ 2 := by rfl

/-- The absolute-multiplicity Alexander rational function using $|N_v|$ in place of $N_v$. -/
noncomputable def absAlexRat (T : DecoratedTree V A) : RatFunc ℚ := (RatFunc.X ^ T.omega - 1) *
  ∏ v ∈ T.zeroCells, ((RatFunc.X : RatFunc ℚ) ^ (T.mult v).natAbs - 1) ^ ((T.valency v : ℤ) - 2)

theorem absAlexRat_def (T : DecoratedTree V A) : T.absAlexRat = (RatFunc.X ^ T.omega - 1) *
    ∏ v ∈ T.zeroCells,
      ((RatFunc.X : RatFunc ℚ) ^ (T.mult v).natAbs - 1) ^ ((T.valency v : ℤ) - 2) := by rfl

/-- The quotient $\Delta''_{|\cdot|}(\mathcal{T}) = \Delta_{|\cdot|}(\mathcal{T}) /
\Delta'(\mathcal{T})$. -/
noncomputable def absAlexDoublePrimeRat (T : DecoratedTree V A) : RatFunc ℚ :=
  T.absAlexRat / T.alexPrimeRat

theorem absAlexDoublePrimeRat_def (T : DecoratedTree V A) :
    T.absAlexDoublePrimeRat = T.absAlexRat / T.alexPrimeRat := by rfl

/-- The quotient $\mathscr{Q}_{|\cdot|}(\mathcal{T}) = \Delta''_{|\cdot|}(\mathcal{T}) /
p(\mathcal{T})^2$. -/
noncomputable def absAlexQRat (T : DecoratedTree V A) : RatFunc ℚ :=
  T.absAlexDoublePrimeRat / T.pRat ^ 2

theorem absAlexQRat_def (T : DecoratedTree V A) :
    T.absAlexQRat = T.absAlexDoublePrimeRat / T.pRat ^ 2 := by rfl

theorem IsPositive.absAlexRat_eq {T : DecoratedTree V A} (h : T.IsPositive) :
    T.absAlexRat = T.alexRat := by
  rw [T.absAlexRat_def, T.alexRat_def]; congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  conv_rhs => rw [← Int.natAbs_of_nonneg (h.mult_pos (T.mem_zeroCells.mp hv)).le, zpow_natCast]

theorem IsPositive.absAlexDoublePrimeRat_eq {T : DecoratedTree V A} (h : T.IsPositive) :
    T.absAlexDoublePrimeRat = T.alexDoublePrimeRat := by
  rw [T.absAlexDoublePrimeRat_def, T.alexDoublePrimeRat_def, h.absAlexRat_eq]

theorem IsPositive.absAlexQRat_eq {T : DecoratedTree V A} (h : T.IsPositive) :
    T.absAlexQRat = T.alexQRat := by
  rw [T.absAlexQRat_def, T.alexQRat_def, h.absAlexDoublePrimeRat_eq]

theorem IsWeaklyPositive.pRat_ne_zero {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    T.pRat ≠ 0 := MSet.ne_zero (MPolRatFunc_subset_MSet h.pRat_mem_MPolRatFunc)

theorem IsWeaklyPositive.alexPrimeRat_ne_zero {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    T.alexPrimeRat ≠ 0 := by
  rw [T.alexPrimeRat_def]; simp_rw [← cyclotomicBaseRat_eq]
  exact mul_ne_zero (inv_ne_zero (cyclotomicBaseRat_ne_zero h.one_le_omega))
    (Finset.prod_ne_zero_iff.mpr fun α hα ↦ cyclotomicBaseRat_ne_zero (T.arrowF_pos hα))

private theorem IsWeaklyPositive.mult_natAbs_pos_of_mem_zeroCells {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) {x : V ⊕ A} (hx : x ∈ T.zeroCells) : 0 < (T.mult x).natAbs := by
  rw [T.mem_zeroCells] at hx; rcases x with v | α
  · exact Int.natAbs_pos.mpr (h.mult_inl_pos v).ne'
  · exact Int.natAbs_pos.mpr (h.mult_inr_ne_zero (T.isZeroCell_inr.mp hx))

theorem IsWeaklyPositive.absAlexRat_ne_zero {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    T.absAlexRat ≠ 0 := by
  rw [T.absAlexRat_def, ← cyclotomicBaseRat_eq]
  exact mul_ne_zero (cyclotomicBaseRat_ne_zero h.one_le_omega)
    (Finset.prod_ne_zero_iff.mpr fun x hx ↦ by
      rw [← cyclotomicBaseRat_eq]
      exact zpow_ne_zero _ (cyclotomicBaseRat_ne_zero (h.mult_natAbs_pos_of_mem_zeroCells hx)))

theorem IsWeaklyPositive.absAlexDoublePrimeRat_ne_zero {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.absAlexDoublePrimeRat ≠ 0 :=
  div_ne_zero h.absAlexRat_ne_zero h.alexPrimeRat_ne_zero

theorem IsWeaklyPositive.absAlexQRat_ne_zero {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    T.absAlexQRat ≠ 0 := div_ne_zero h.absAlexDoublePrimeRat_ne_zero (pow_ne_zero 2 h.pRat_ne_zero)

theorem IsPositive.pRat_ne_zero {T : DecoratedTree V A} (h : T.IsPositive) : T.pRat ≠ 0 :=
  h.isWeaklyPositive.pRat_ne_zero

theorem IsPositive.alexPrimeRat_ne_zero {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexPrimeRat ≠ 0 := h.isWeaklyPositive.alexPrimeRat_ne_zero

theorem IsPositive.alexRat_ne_zero {T : DecoratedTree V A} (h : T.IsPositive) : T.alexRat ≠ 0 :=
  h.absAlexRat_eq ▸ h.isWeaklyPositive.absAlexRat_ne_zero

theorem IsPositive.alexDoublePrimeRat_ne_zero {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexDoublePrimeRat ≠ 0 := h.absAlexDoublePrimeRat_eq ▸
  h.isWeaklyPositive.absAlexDoublePrimeRat_ne_zero

theorem IsPositive.alexQRat_ne_zero {T : DecoratedTree V A} (h : T.IsPositive) : T.alexQRat ≠ 0 :=
  h.absAlexQRat_eq ▸ h.isWeaklyPositive.absAlexQRat_ne_zero

end Def513

/-! ### Lemma 5.15(c, d): Splitting formulas, sharp positivity, and refutation -/

section Lemma515CD

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem absAlexDoublePrimeRat_eq_of_isWeaklyPositive {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) :
    T.absAlexDoublePrimeRat = (cyclotomicBaseRat T.omega) ^ 2 *
      (∏ x ∈ T.zeroCells, (cyclotomicBaseRat (T.mult x).natAbs) ^ ((T.valency x : ℤ) - 2)) /
      (∏ α ∈ T.nonZeroArrows, cyclotomicBaseRat (T.arrowF α)) := by
  have hω := cyclotomicBaseRat_ne_zero h.one_le_omega
  have hden : (∏ α ∈ T.nonZeroArrows, cyclotomicBaseRat (T.arrowF α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α hα ↦ cyclotomicBaseRat_ne_zero (T.arrowF_pos hα)
  rw [T.absAlexDoublePrimeRat_def, T.absAlexRat_def, T.alexPrimeRat_def]
  simp only [← cyclotomicBaseRat_eq]
  field_simp [hω, hden]

private theorem absAlexDoublePrimeRat_enSplitLeft_eq (T : DecoratedTree V A)
    (h : T.IsWeaklyPositive) {v₁ : V} {x₂ : V ⊕ A} (hadj : T.graph.Adj (.inl v₁) x₂) :
    (T.enSplitLeft hadj).absAlexDoublePrimeRat =
      (cyclotomicBaseRat (T.enSplitLeft hadj).omega) ^ 2 *
        (cyclotomicBaseRat (T.edgeRho s(.inl v₁, x₂)))⁻¹ *
        (∏ x ∈ (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
          s(.inl v₁, x₂) ∉ (T.uniquePath (.inl v₁) x).edges }).toFinset,
          (cyclotomicBaseRat (T.mult x).natAbs) ^ ((T.valency x : ℤ) - 2)) /
        (∏ α ∈ T.arrowDirCompl (.inl v₁) s(.inl v₁, x₂), cyclotomicBaseRat (T.arrowF α)) := by
  classical
  let Z₁ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(.inl v₁, x₂) ∉ (T.uniquePath (.inl v₁) x).edges }).toFinset
  let A₁ := T.arrowDirCompl (.inl v₁) s(.inl v₁, x₂)
  let T₁ := T.enSplitLeft hadj
  have h₁ : T₁.IsWeaklyPositive := h.enSplitLeft hadj
  let z₀ : T.CutVert (.inl v₁) x₂ ⊕ (T.CutArrow (.inl v₁) x₂ ⊕ Unit) := .inr (.inr ())
  let b₀ : T.CutArrow (.inl v₁) x₂ ⊕ Unit := .inr ()
  have hprod_Z : (∏ z ∈ T₁.zeroCells.erase z₀,
      (cyclotomicBaseRat (T₁.mult z).natAbs) ^ ((T₁.valency z : ℤ) - 2)) =
      ∏ x ∈ Z₁, (cyclotomicBaseRat (T.mult x).natAbs) ^ ((T.valency x : ℤ) - 2) := by
    refine Finset.prod_bij (fun z _ ↦ T.cutCellToOrig hadj z) (fun z hz ↦ by
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
      rw [T₁.mem_zeroCells] at hm; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rcases z with v | (α | ⟨⟩)
      · exact ⟨T.isZeroCell_inl v.1, v.2⟩
      · rw [T₁.isZeroCell_inr, T₁.mem_zeroArrows] at hm
        exact ⟨T.isZeroCell_inr.mpr (T.mem_zeroArrows.mpr ((T.enSplitLeft_f_inl hadj α) ▸ hm)),
          α.2⟩
      · exact (hne rfl).elim) (fun _ _ _ _ heq ↦ T.cutCellToOrig_injective hadj heq) (fun x hx ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      refine ⟨T.liftCutCell x hx.2, ?_, T.cutCellToOrig_liftCutCell hadj hx.2⟩
      rw [Finset.mem_erase, T₁.mem_zeroCells]; refine ⟨T.liftCutCell_ne_new hx.2, ?_⟩
      rcases x with v | α
      · exact T₁.isZeroCell_inl ⟨v, hx.2⟩
      · rw [T.liftCutCell_inr, T₁.isZeroCell_inr, T₁.mem_zeroArrows]
        exact (T.enSplitLeft_f_inl hadj ⟨α, hx.2⟩).trans
          (T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx.1))) (fun z hz ↦ by
      have hne : z ≠ z₀ := (Finset.mem_erase.mp hz).1
      have hval : T₁.valency z = T.valency (T.cutCellToOrig hadj z) := by
        dsimp only [T₁]; rw [T.enSplitLeft_def]; exact T.cutBranch_valency_of_ne_new hadj _ hne
      rw [T.mult_enSplitLeft_of_ne_new hadj hne, hval])
  have hprod_A : (∏ β ∈ T₁.nonZeroArrows.erase b₀, cyclotomicBaseRat (T₁.arrowF β)) =
      ∏ α ∈ A₁, cyclotomicBaseRat (T.arrowF α) := by
    symm; refine Finset.prod_bij (fun α hα ↦ .inl ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩)
      (fun α hα ↦ by
        rw [Finset.mem_erase, T₁.mem_nonZeroArrows]
        exact ⟨by simp [b₀], fun h0 ↦ T.mem_nonZeroArrows.mp (T.mem_arrowDirCompl.mp hα).1
          ((T.enSplitLeft_f_inl hadj ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩).symm.trans h0)⟩)
      (fun _ _ _ _ heq ↦ Subtype.mk.inj (Sum.inl.inj heq)) (fun β hβ ↦ by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hβ; rw [T₁.mem_nonZeroArrows] at hm
        rcases β with α | ⟨⟩
        · rw [T.enSplitLeft_f_inl] at hm
          exact ⟨α.1, T.mem_arrowDirCompl.mpr ⟨T.mem_nonZeroArrows.mpr hm, α.2⟩, rfl⟩
        · exact (hne rfl).elim)
      (fun α hα ↦ by rw [T.arrowF_enSplitLeft_inl hadj ⟨α, (T.mem_arrowDirCompl.mp hα).2⟩])
  have hρ_ne := cyclotomicBaseRat_ne_zero (T.edgeRho_pos_of_mem_posMultVerts
    (h.posMultVerts_eq_univ ▸ Finset.mem_univ v₁) (T.graph.mem_edgeSet.mpr hadj)
    (Sym2.mem_mk_left _ _))
  have hA₁_ne : (∏ α ∈ A₁, cyclotomicBaseRat (T.arrowF α)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun α hα ↦ cyclotomicBaseRat_ne_zero (T.arrowF_pos (T.mem_arrowDirCompl.mp hα).1)
  rw [absAlexDoublePrimeRat_eq_of_isWeaklyPositive h₁]
  by_cases hp₁ : T.pVal (.inl v₁) s(.inl v₁, x₂) = 0
  · have hz₀ : z₀ ∈ T₁.zeroCells := by
      rw [T₁.mem_zeroCells, isZeroCell_inr, T.new_mem_zeroArrows_enSplitLeft_iff hadj]; exact hp₁
    have hb₀ : b₀ ∉ T₁.nonZeroArrows :=
      mt (T.new_mem_nonZeroArrows_enSplitLeft_iff hadj).mp (not_not.mpr hp₁)
    have hmult_z₀ : (T₁.mult z₀).natAbs = T.edgeRho s(.inl v₁, x₂) := by
      change ((T.enSplitLeft hadj).mult (.inr (.inr ()))).natAbs = _
      rw [T.mult_enSplitLeft_new, T.edgeRho_mk, hp₁, Int.gcd_zero_left]
    have hval_z₀ : (T₁.valency z₀ : ℤ) - 2 = -1 := by
      change ((T₁.valency (.inr (.inr ())) : ℤ) - 2) = -1; rw [T₁.valency_inr]; norm_num
    rw [← Finset.mul_prod_erase T₁.zeroCells _ hz₀, hmult_z₀, hval_z₀, zpow_neg_one,
      ← Finset.erase_eq_of_notMem hb₀, hprod_Z, hprod_A]
    dsimp only [T₁, Z₁, A₁]; ring
  · have hz₀ : z₀ ∉ T₁.zeroCells := by
      rw [T₁.mem_zeroCells, isZeroCell_inr, T.new_mem_zeroArrows_enSplitLeft_iff hadj]; exact hp₁
    have hb₀ : b₀ ∈ T₁.nonZeroArrows := (T.new_mem_nonZeroArrows_enSplitLeft_iff hadj).mpr hp₁
    have hF_b₀ : T₁.arrowF b₀ = T.edgeRho s(.inl v₁, x₂) := by
      change (T.enSplitLeft hadj).arrowF (.inr ()) = _
      rw [T.arrowF_enSplitLeft_inr, T.enSplitDegree_def, T.edgeRho_mk]
    rw [← Finset.erase_eq_of_notMem hz₀, ← Finset.mul_prod_erase T₁.nonZeroArrows _ hb₀,
      hF_b₀, hprod_Z, hprod_A]
    dsimp only [T₁, Z₁, A₁]; field_simp [hρ_ne, hA₁_ne]

/-- Unconditional absolute-multiplicity Lemma 5.15(c) for weakly positive decorated trees:
$\Delta''_{|\cdot|}(\mathcal{T}) = W(\mathcal{T}, e)^2 \Delta''_{|\cdot|}(\mathcal{T}_1)
\Delta''_{|\cdot|}(\mathcal{T}_2)$. -/
theorem IsWeaklyPositive.absAlexDoublePrimeRat_enSplitEdge {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.absAlexDoublePrimeRat = T.enSplitWRat s(.inl v₁, .inl v₂) ^ 2 *
      (T.enSplitLeft hadj).absAlexDoublePrimeRat *
      (T.enSplitRight hadj).absAlexDoublePrimeRat := by
  classical
  let Z₁ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) x).edges }).toFinset
  let Z₂ := (Set.toFinite { x : V ⊕ A | T.IsZeroCell x ∧
    s(.inl v₂, .inl v₁) ∉ (T.uniquePath (.inl v₂) x).edges }).toFinset
  have hZ_part : T.zeroCells = Z₁ ∪ Z₂ := by
    ext x; simp only [T.mem_zeroCells, Finset.mem_union, Z₁, Z₂, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, T.notMem_edges_uniquePath_symm_iff hadj]; tauto
  have hZ_disj : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact hx₁.2 ((T.notMem_edges_uniquePath_symm_iff hadj x).mp hx₂.2)
  have hA_compl : T.arrowDirCompl (.inl v₂) s(.inl v₂, .inl v₁) =
      T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) := by
    rw [T.arrowDirCompl_eq_arrowDir hadj.symm, Sym2.eq_swap]
  have hA_part : T.nonZeroArrows = T.arrowDirCompl (.inl v₁) s(.inl v₁, .inl v₂) ∪
      T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂) := by
    ext α; simp only [Finset.mem_union, T.mem_arrowDirCompl, T.mem_arrowDir]; tauto
  have hA_disj : Disjoint (T.arrowDirCompl (.inl v₁) s(.inl v₁, .inl v₂))
      (T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (T.mem_arrowDirCompl.mp h1).2 (T.mem_arrowDir.mp h2).2
  have hω₁_ne := cyclotomicBaseRat_ne_zero (h.enSplitLeft hadj).one_le_omega
  have hω₂_ne := cyclotomicBaseRat_ne_zero (h.enSplitRight hadj).one_le_omega
  have hρ_ne := cyclotomicBaseRat_ne_zero (T.edgeRho_pos_of_mem_posMultVerts
    (h.posMultVerts_eq_univ ▸ Finset.mem_univ v₁) (T.graph.mem_edgeSet.mpr hadj)
    (Sym2.mem_mk_left _ _))
  have hden₁ : (∏ α ∈ T.arrowDirCompl (.inl v₁) s(.inl v₁, .inl v₂),
      cyclotomicBaseRat (T.arrowF α)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα ↦
    cyclotomicBaseRat_ne_zero (T.arrowF_pos (T.mem_arrowDirCompl.mp hα).1)
  have hden₂ : (∏ α ∈ T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂),
      cyclotomicBaseRat (T.arrowF α)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα ↦
    cyclotomicBaseRat_ne_zero (T.arrowF_pos (T.mem_arrowDir.mp hα).1)
  have hleft := T.absAlexDoublePrimeRat_enSplitLeft_eq h hadj
  have hright : (T.enSplitRight hadj).absAlexDoublePrimeRat =
      (cyclotomicBaseRat (T.enSplitRight hadj).omega) ^ 2 *
        (cyclotomicBaseRat (T.edgeRho s(.inl v₁, .inl v₂)))⁻¹ *
        (∏ x ∈ Z₂, (cyclotomicBaseRat (T.mult x).natAbs) ^ ((T.valency x : ℤ) - 2)) /
        (∏ α ∈ T.arrowDir (.inl v₁) s(.inl v₁, .inl v₂), cyclotomicBaseRat (T.arrowF α)) := by
    have hraw := T.absAlexDoublePrimeRat_enSplitLeft_eq h hadj.symm
    rwa [← T.enSplitRight_eq_enSplitLeft_symm hadj, hA_compl,
      congrArg T.edgeRho (Sym2.eq_swap : s(.inl v₂, .inl v₁) = s(.inl v₁, .inl v₂))] at hraw
  rw [← T.enSplitW_mul_omega_quotient h hadj, absAlexDoublePrimeRat_eq_of_isWeaklyPositive h,
    hleft, hright, hZ_part, Finset.prod_union hZ_disj, hA_part, Finset.prod_union hA_disj]
  dsimp only [Z₁]; field_simp [hω₁_ne, hω₂_ne, hρ_ne, hden₁, hden₂]

theorem absAlexDoublePrimeRat_enSplitEdge (T : DecoratedTree V A) (h : T.IsWeaklyPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.absAlexDoublePrimeRat = T.enSplitWRat s(.inl v₁, .inl v₂) ^ 2 *
      (T.enSplitLeft hadj).absAlexDoublePrimeRat * (T.enSplitRight hadj).absAlexDoublePrimeRat :=
  h.absAlexDoublePrimeRat_enSplitEdge hadj

/-- Unconditional absolute-multiplicity Lemma 5.15(d) for weakly positive decorated trees:
$\mathscr{Q}_{|\cdot|}(\mathcal{T}) = \mathscr{Q}_{|\cdot|}(\mathcal{T}_1)
\mathscr{Q}_{|\cdot|}(\mathcal{T}_2)$. -/
theorem IsWeaklyPositive.absAlexQRat_enSplitEdge {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.absAlexQRat = (T.enSplitLeft hadj).absAlexQRat * (T.enSplitRight hadj).absAlexQRat := by
  have hp₁ := (h.enSplitLeft hadj).pRat_ne_zero; have hp₂ := (h.enSplitRight hadj).pRat_ne_zero
  have hW := T.enSplitWRat_ne_zero s(.inl v₁, .inl v₂)
  rw [T.absAlexQRat_def, (T.enSplitLeft hadj).absAlexQRat_def,
    (T.enSplitRight hadj).absAlexQRat_def, h.absAlexDoublePrimeRat_enSplitEdge hadj,
    T.pRat_enSplitEdge h hadj]
  field_simp [hp₁, hp₂, hW]

theorem absAlexQRat_enSplitEdge (T : DecoratedTree V A) (h : T.IsWeaklyPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.absAlexQRat = (T.enSplitLeft hadj).absAlexQRat * (T.enSplitRight hadj).absAlexQRat :=
  h.absAlexQRat_enSplitEdge hadj

/-- Sharp conditional Lemma 5.15(c) for positive decorated trees: under the sign condition
ensuring positivity of both EN-splitting branches,
$\Delta''(\mathcal{T}) = W(\mathcal{T}, e)^2 \Delta''(\mathcal{T}_1) \Delta''(\mathcal{T}_2)$. -/
theorem IsPositive.alexDoublePrimeRat_enSplitEdge {T : DecoratedTree V A} (h : T.IsPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    (hp : (T.pVal (.inl v₁) s(.inl v₁, .inl v₂) = 0 →
        0 < T.pVal (.inl v₂) s(.inl v₁, .inl v₂)) ∧
      (T.pVal (.inl v₂) s(.inl v₁, .inl v₂) = 0 →
        0 < T.pVal (.inl v₁) s(.inl v₁, .inl v₂))) :
    T.alexDoublePrimeRat = T.enSplitWRat s(.inl v₁, .inl v₂) ^ 2 *
      (T.enSplitLeft hadj).alexDoublePrimeRat * (T.enSplitRight hadj).alexDoublePrimeRat := by
  have h₁ := T.enSplitLeft_isPositive h hadj hp.1
  have h₂ := T.enSplitRight_isPositive h hadj hp.2
  rw [← h.absAlexDoublePrimeRat_eq, ← h₁.absAlexDoublePrimeRat_eq, ← h₂.absAlexDoublePrimeRat_eq]
  exact h.isWeaklyPositive.absAlexDoublePrimeRat_enSplitEdge hadj

/-- Sharp conditional Lemma 5.15(d) for positive decorated trees: under the sign condition
ensuring positivity of both EN-splitting branches,
$\mathscr{Q}(\mathcal{T}) = \mathscr{Q}(\mathcal{T}_1) \mathscr{Q}(\mathcal{T}_2)$. -/
theorem IsPositive.alexQRat_enSplitEdge {T : DecoratedTree V A} (h : T.IsPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    (hp : (T.pVal (.inl v₁) s(.inl v₁, .inl v₂) = 0 →
        0 < T.pVal (.inl v₂) s(.inl v₁, .inl v₂)) ∧
      (T.pVal (.inl v₂) s(.inl v₁, .inl v₂) = 0 →
        0 < T.pVal (.inl v₁) s(.inl v₁, .inl v₂))) :
    T.alexQRat = (T.enSplitLeft hadj).alexQRat * (T.enSplitRight hadj).alexQRat := by
  have h₁ := T.enSplitLeft_isPositive h hadj hp.1
  have h₂ := T.enSplitRight_isPositive h hadj hp.2
  rw [← h.absAlexQRat_eq, ← h₁.absAlexQRat_eq, ← h₂.absAlexQRat_eq]
  exact h.isWeaklyPositive.absAlexQRat_enSplitEdge hadj

end Lemma515CD

/-! ### Counterexample evaluations and literal refutation of Lemma 5.15(c, d) -/

section Refutation515CD

private theorem getVert_one_eq_snd' {X : Type*} {G : SimpleGraph X} {x y : X} :
    ∀ (p : G.Walk x y), ¬p.Nil → p.getVert 1 = p.snd
  | .nil, h => (h .nil).elim
  | .cons _ _, _ => rfl

private theorem arrowNeighbor_eq_inl_of_nonempty {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) [Nonempty V] (α : A) : ∃ v : V, T.arrowNeighbor α = .inl v := by
  let v₀ : V := Classical.arbitrary V; let p := T.uniquePath (.inr α) (.inl v₀)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inr_ne_inl
  have hsnd : p.snd = T.arrowNeighbor α := T.adj_inr_iff.mp (p.adj_snd hnil)
  have hget1 : p.getVert 1 = p.snd := getVert_one_eq_snd' p hnil
  rcases Nat.lt_or_ge 1 p.length with hlt | hle
  · obtain ⟨v, hv⟩ := T.exists_inl_getVert_of_isPath (T.uniquePath_isPath _ _) Nat.zero_lt_one hlt
    exact ⟨v, hsnd.symm.trans (hget1.symm.trans hv)⟩
  · have hlen1 : p.length = 1 := by
      have := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil; omega
    have hg := p.getVert_length; rw [hlen1] at hg; exact ⟨v₀, hsnd.symm.trans (hget1.symm.trans hg)⟩

private theorem one_vert_valency_eq_card_arrows {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) (hcard : Fintype.card V = 1) (v : V) :
    T.valency (.inl v) = Fintype.card A := by
  classical
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hne : Nonempty V := ⟨v⟩
  rw [T.valency_eq_ncard_neighborSet]
  have hnb : T.graph.neighborSet (.inl v) = Sum.inr '' Set.univ := by
    ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun hz ↦ ?_, fun ⟨α, h⟩ ↦ h ▸ ?_⟩
    · rcases z with w | α
      · exact (hz.ne (congrArg Sum.inl (Subsingleton.elim v w))).elim
      · exact ⟨α, rfl⟩
    · obtain ⟨w, hw⟩ := T.arrowNeighbor_eq_inl_of_nonempty α
      rw [Subsingleton.elim w v] at hw; exact (hw ▸ T.arrowNeighbor_adj α).symm
  rw [hnb, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card]

private theorem notMem_edges_uniquePath_inl_inr_of_adj {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {v₁ v₂ : V} {α : A} (hz : T.graph.Adj (.inl v₂) (.inr α)) :
    s(.inl v₂, .inl v₁) ∉ (T.uniquePath (.inl v₂) (.inr α)).edges := by
  rw [T.uniquePath_adj hz, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.mem_singleton]
  intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

private theorem uniquePath_cons_cons_nil {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {x y z : V ⊕ A} (hxy : T.graph.Adj x y) (hyz : T.graph.Adj y z)
    (hne : x ≠ z) : T.uniquePath x z = .cons hxy (.cons hyz .nil) := by
  refine T.uniquePath_eq_of_isPath ?_
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil]
  simp [hne, hxy.ne, hyz.ne]

private theorem pathQStar_cons_cons_nil_eq_one {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {x y z : V ⊕ A} (hxy : T.graph.Adj x y) (hyz : T.graph.Adj y z)
    (hne : x ≠ z) (hval : T.valency y = 2) : T.pathQStar (T.uniquePath x z) = 1 := by
  have hwalk := T.uniquePath_cons_cons_nil hxy hyz hne
  have hIoo : Finset.Ioo 0 (SimpleGraph.Walk.cons hxy (.cons hyz .nil)).length = {1} := by
    ext i; simp [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega
  rw [hwalk, T.pathQStar_def, hIoo, Finset.prod_singleton]
  exact T.pathBigQ_eq_one_of_valency_eq_two (hwalk ▸ T.uniquePath_isPath _ _)
    Nat.zero_lt_one (by simp) (by simpa [SimpleGraph.Walk.getVert] using hval)

private theorem counterexample515_cut_arrow_cards :
    Fintype.card (counterexample515.CutArrow (.inl 0) (.inl 1)) = 1 ∧
      ∃ α₀ : counterexample515.CutArrow (.inl 0) (.inl 1),
        (∀ α, α = α₀) ∧ α₀.1 ∈ counterexample515.nonZeroArrows := by
  classical
  let T := counterexample515; let hadj := counterexample515_adj
  let hpos := counterexample515_isPositive
  let S₁ : Finset (Fin 3) :=
    Finset.univ.filter fun α ↦ s(.inl 0, .inl 1) ∉ (T.uniquePath (.inl 0) (.inr α)).edges
  let S₂ : Finset (Fin 3) :=
    Finset.univ.filter fun α ↦ s(.inl 0, .inl 1) ∈ (T.uniquePath (.inl 0) (.inr α)).edges
  have hsum_card : S₁.card + S₂.card = 3 := by
    simpa [S₁, S₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun α ↦ s(.inl 0, .inl 1) ∉ (T.uniquePath (.inl 0) (.inr α)).edges
  have hS₁_nz_ne : ∃ α ∈ T.nonZeroArrows,
      s(.inl 0, .inl 1) ∉ (T.uniquePath (.inl 0) (.inr α)).edges := by
    by_contra! h_all
    have hdir : T.arrowDir (.inl 1) s(.inl 0, .inl 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro α hα; rw [T.mem_arrowDir] at hα
      exact (T.notMem_edges_uniquePath_symm_iff hadj (.inr α)).mpr (h_all α hα.1)
        (by simpa only [Sym2.eq_swap] using hα.2)
    have hp1 : counterexample515.pVal (.inl 1) s(.inl 0, .inl 1) = 0 := by
      change T.pVal (.inl 1) s(.inl 0, .inl 1) = 0; rw [T.pVal_def]
      exact Finset.sum_eq_zero fun α _ ↦ (Finset.notMem_empty α.1 (hdir ▸ α.2)).elim
    rw [counterexample515_pVal_one] at hp1; omega
  have hS₁_ne : S₁.Nonempty :=
    let ⟨α₀, _, h⟩ := hS₁_nz_ne; ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have h1_adj_mem_S₂ : ∀ {γ : Fin 3}, T.graph.Adj (.inl 1) (.inr γ) → γ ∈ S₂ := fun {γ} hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ γ,
      (T.notMem_edges_uniquePath_symm_iff hadj (.inr γ)).mp
        (T.notMem_edges_uniquePath_inl_inr_of_adj hz)⟩
  have hS₂_ne : S₂.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnb_empty : (Set.toFinite { z : { z : Fin 2 ⊕ Fin 3 //
        T.graph.Adj (.inl 1) z } | z.1 ≠ .inl 0 }).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨z, hz⟩ hzm
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hzm
      rcases z with w | α
      · fin_cases w <;> [exact hzm rfl; exact hz.ne rfl]
      · exact Finset.notMem_empty α (hemp ▸ h1_adj_mem_S₂ hz)
    have hmult := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj.symm (T.isZeroCell_inl 1)
    rw [Sym2.eq_swap, T.adjBigQ_def, hnb_empty, Finset.prod_empty] at hmult
    change T.mult (.inl 1) = 1 * counterexample515.pVal (.inl 1) s(.inl 0, .inl 1) +
      T.adjDec hadj.symm * counterexample515.pVal (.inl 0) s(.inl 0, .inl 1) at hmult
    rw [counterexample515_pVal_one, counterexample515_pVal_zero, mul_zero, add_zero, one_mul]
      at hmult
    have hm1 : 0 < T.mult (.inl 1) := hpos.mult_inl_pos 1; omega
  have hS₂_ne_one : S₂.card ≠ 1 := by
    intro hcard1; obtain ⟨β, hβ_eq⟩ := Finset.card_eq_one.mp hcard1
    have hβ_mem : β ∈ S₂ := hβ_eq ▸ Finset.mem_singleton_self β
    have hβ_edge : s(.inl 0, .inl 1) ∈ (T.uniquePath (.inl 0) (.inr β)).edges :=
      (Finset.mem_filter.mp hβ_mem).2
    have h1β : T.graph.Adj (.inl 1) (.inr β) := by
      have hnot1 : s(.inl 1, .inl 0) ∉ (T.uniquePath (.inl 1) (.inr β)).edges :=
        (T.notMem_edges_uniquePath_symm_iff hadj (.inr β)).mpr hβ_edge
      let p := T.uniquePath (.inl 1) (.inr β)
      have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
      have hsnd := p.adj_snd hnil
      have he_mem : s(.inl 1, p.snd) ∈ p.edges :=
        p.edge_firstDart hnil ▸ List.mem_map_of_mem (p.firstDart_mem_darts hnil)
      rcases hps : p.snd with w | γ
      · fin_cases w <;> [exact (hnot1 (hps ▸ he_mem)).elim; exact (hsnd.ne hps.symm).elim]
      · have hmem_supp : Sum.inr γ ∈ p.support := by
          rw [← hps, ← getVert_one_eq_snd' p hnil]; exact p.getVert_mem_support 1
        rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hmem_supp with h1 | h2
        · cases h1
        · cases Sum.inr.inj h2; rwa [← hps]
    have hnb_set : T.graph.neighborSet (.inl 1) = {.inl 0, .inr β} := by
      ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hadj.symm; exact h1β]⟩
      rcases z with w | γ
      · fin_cases w <;> [exact Or.inl rfl; exact (hz.ne rfl).elim]
      · have hm0 := h1_adj_mem_S₂ hz; rw [hβ_eq, Finset.mem_singleton] at hm0
        exact Or.inr (congrArg Sum.inr hm0)
    have hval1 : T.valency (.inl 1) = 2 := by
      rw [T.valency_eq_ncard_neighborSet, hnb_set, Set.ncard_pair Sum.inl_ne_inr]
    have hnb_eq : (Set.toFinite { z : { z : Fin 2 ⊕ Fin 3 //
        T.graph.Adj (.inl 1) z } | z.1 ≠ .inl 0 }).toFinset = {⟨.inr β, h1β⟩} := by
      ext ⟨z, hz⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, Subtype.mk.injEq]
      refine ⟨fun hzne ↦ ?_, fun h ↦ h ▸ Sum.inr_ne_inl⟩
      have hm : z ∈ ({.inl 0, .inr β} : Set _) := hnb_set ▸ (hz : z ∈ T.graph.neighborSet (.inl 1))
      rcases hm with rfl | rfl
      · exact (hzne rfl).elim
      · rfl
    have hQ : T.adjBigQ hadj.symm = T.adjDec h1β := by
      rw [T.adjBigQ_def, hnb_eq, Finset.prod_singleton]
    by_cases hβnz : β ∈ T.nonZeroArrows
    · have hdir0 : T.arrowDir (.inl 0) s(.inl 0, .inl 1) = {β} := by
        ext γ; simp only [T.mem_arrowDir, Finset.mem_singleton]
        exact ⟨fun ⟨_, hγ⟩ ↦ by
          have hm : γ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩
          rwa [hβ_eq, Finset.mem_singleton] at hm, fun h ↦ h ▸ ⟨hβnz, hβ_edge⟩⟩
      have hqstar := T.pathQStar_cons_cons_nil_eq_one hadj h1β Sum.inl_ne_inr hval1
      have hp0 : counterexample515.pVal (.inl 0) s(.inl 0, .inl 1) = T.f β := by
        have hattach : (T.arrowDir (.inl 0) s(.inl 0, .inl 1)).attach =
            {⟨β, hdir0 ▸ Finset.mem_singleton_self β⟩} := by
          ext ⟨γ, hγ⟩
          simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          rw [hdir0, Finset.mem_singleton] at hγ; exact hγ
        change T.pVal (.inl 0) s(.inl 0, .inl 1) = _
        rw [T.pVal_def, hattach, Finset.sum_singleton, T.xHatVal_eq_f_mul_pathQStar, hqstar,
          mul_one]
      rw [counterexample515_pVal_zero] at hp0; exact T.mem_nonZeroArrows.mp hβnz hp0.symm
    · have hβz := T.mem_zeroArrows.mpr (not_not.mp (by simpa [T.mem_nonZeroArrows] using hβnz))
      have hmult1 := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj.symm (T.isZeroCell_inl 1)
      rw [Sym2.eq_swap] at hmult1
      change T.mult (.inl 1) = T.adjBigQ hadj.symm * counterexample515.pVal (.inl 1)
        s(.inl 0, .inl 1) + T.adjDec hadj.symm * counterexample515.pVal (.inl 0) s(.inl 0, .inl 1)
        at hmult1
      rw [hQ, counterexample515_pVal_one, counterexample515_pVal_zero, mul_zero, add_zero] at hmult1
      have hmult2 : T.mult (.inl 1) = T.adjDec h1β * T.mult (.inr β) :=
        T.mult_inl_eq_adjDec_mul_mult_inr h1β hβz
      have hpos1 : 0 < T.mult (.inl 1) := hpos.mult_inl_pos 1
      have hposβ : 0 < T.mult (.inr β) := hpos.mult_pos (T.isZeroCell_inr.mpr hβz)
      have hq_ne : T.adjDec h1β ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmult1; omega
      have hmultβ : T.mult (.inr β) = -1 := mul_left_cancel₀ hq_ne (hmult2.symm.trans hmult1); omega
  have hS₁_card1 : S₁.card = 1 := by have := hS₁_ne.card_pos; have := hS₂_ne.card_pos; omega
  obtain ⟨α₀, hα₀_eq⟩ := Finset.card_eq_one.mp hS₁_card1
  have hα₀_mem : α₀ ∈ S₁ := hα₀_eq ▸ Finset.mem_singleton_self α₀
  have hα₀_not : s(.inl 0, .inl 1) ∉ (T.uniquePath (.inl 0) (.inr α₀)).edges :=
    (Finset.mem_filter.mp hα₀_mem).2
  let α₀' : T.CutArrow (.inl 0) (.inl 1) := ⟨α₀, hα₀_not⟩
  have huniq : ∀ α : T.CutArrow (.inl 0) (.inl 1), α = α₀' := fun α ↦ Subtype.ext <| by
    have hm : α.1 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ α.1, α.2⟩; simpa [hα₀_eq] using hm
  have hα₀_nz : α₀ ∈ T.nonZeroArrows := by
    obtain ⟨γ, hγnz, hγnot⟩ := hS₁_nz_ne
    have hm : γ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγnot⟩
    rw [hα₀_eq, Finset.mem_singleton] at hm; exact hm ▸ hγnz
  exact ⟨Fintype.card_eq_one_iff.mpr ⟨α₀', huniq⟩, α₀', huniq, hα₀_nz⟩

private theorem counterexample515_cut_vert_card :
    Fintype.card (counterexample515.CutVert (.inl 0) (.inl 1)) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  fin_cases v
  · rfl
  · exfalso; dsimp at hv ⊢; apply hv
    rw [counterexample515.uniquePath_adj counterexample515_adj, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_self

private theorem enSplitLeft_counterexample515_evals :
    let T₁ := counterexample515.enSplitLeft counterexample515_adj
    T₁.alexDoublePrimeRat = -RatFunc.X ∧ T₁.alexQRat = -RatFunc.X ∧
      T₁.absAlexDoublePrimeRat = 1 ∧ T₁.absAlexQRat = 1 := by
  classical
  let T := counterexample515; let hadj := counterexample515_adj; let T₁ := T.enSplitLeft hadj
  have h₁ : T₁.IsWeaklyPositive := counterexample515_isPositive.isWeaklyPositive.enSplitLeft hadj
  have hcardV := counterexample515_cut_vert_card
  obtain ⟨hcardA, α₀, huniqA, hα₀_nz⟩ := counterexample515_cut_arrow_cards
  let v₀ : T.CutVert (.inl 0) (.inl 1) := ⟨0, by simp⟩
  let _ : Nonempty (T.CutVert (.inl 0) (.inl 1)) := ⟨v₀⟩
  have huniqV : ∀ v : T.CutVert (.inl 0) (.inl 1), v = v₀ := fun v ↦
    @Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp hcardV.le) v v₀
  have hval_v₀ : T₁.valency (.inl v₀) = 2 := by
    rw [one_vert_valency_eq_card_arrows T₁ hcardV v₀, Fintype.card_sum, hcardA, Fintype.card_unit]
  have hnz_eq : T₁.nonZeroArrows = {.inl α₀} := by
    ext β; rw [T₁.mem_nonZeroArrows, Finset.mem_singleton]
    rcases β with α | ⟨⟩
    · rw [T.enSplitLeft_f_inl]; exact ⟨fun _ ↦ congrArg Sum.inl (huniqA α),
        fun _ ↦ (huniqA α).symm ▸ T.mem_nonZeroArrows.mp hα₀_nz⟩
    · rw [T.enSplitLeft_f_inr]
      change counterexample515.pVal (.inl 0) s(.inl 0, .inl 1) ≠ 0 ↔ Sum.inr () = Sum.inl α₀
      rw [counterexample515_pVal_zero]; simp
  have hz_eq : T₁.zeroArrows = {.inr ()} := by
    ext β; rw [T₁.mem_zeroArrows, Finset.mem_singleton]
    rcases β with α | ⟨⟩
    · rw [T.enSplitLeft_f_inl]
      exact ⟨fun h0 ↦ (T.mem_nonZeroArrows.mp hα₀_nz (huniqA α ▸ h0)).elim, fun h ↦ by cases h⟩
    · rw [T.enSplitLeft_f_inr]
      change counterexample515.pVal (.inl 0) s(.inl 0, .inl 1) = 0 ↔ Sum.inr () = Sum.inr ()
      rw [counterexample515_pVal_zero]; simp
  have hzc_eq : T₁.zeroCells = {.inl v₀, .inr (.inr ())} := by
    ext z; rw [T₁.mem_zeroCells, Finset.mem_insert, Finset.mem_singleton]
    rcases z with v | β
    · simp [huniqV v]
    · rw [T₁.isZeroCell_inr, hz_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ Or.inr (congrArg Sum.inr h), fun h ↦ by
        rcases h with h | h <;> [cases h; exact Sum.inr.inj h]⟩
  have hadj_v₀_new : T₁.graph.Adj (.inl v₀) (.inr (.inr ())) := by
    have hanc : T.cutAnchor hadj = .inl v₀ := by rw [T.cutAnchor_def, liftCutCell_inl]
    rw [← hanc]; dsimp only [T₁]; rw [T.enSplitLeft_def]; exact T.cutBranch_adj_anchor_new hadj _
  have hadj_v₀_old : T₁.graph.Adj (.inl v₀) (.inr (.inl α₀)) := by
    obtain ⟨w, hw⟩ := T₁.arrowNeighbor_eq_inl_of_nonempty (.inl α₀)
    rw [huniqV w] at hw; exact (hw ▸ T₁.arrowNeighbor_adj (.inl α₀)).symm
  have hmult_new : T₁.mult (.inr (.inr ())) = -1 := by
    dsimp only [T₁]; rw [T.mult_enSplitLeft_new]; exact counterexample515_pVal_one
  have hf_α₀ : T₁.f (.inl α₀) = -1 := by
    have hattach : T₁.nonZeroArrows.attach =
        {⟨.inl α₀, hnz_eq ▸ Finset.mem_singleton_self _⟩} := by
      ext ⟨β, hβ⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [hnz_eq, Finset.mem_singleton] at hβ; exact hβ
    have hqstar := T₁.pathQStar_cons_cons_nil_eq_one hadj_v₀_new.symm hadj_v₀_old (by simp) hval_v₀
    have hzc : T₁.IsZeroCell (.inr (.inr ())) :=
      T₁.isZeroCell_inr.mpr (hz_eq ▸ Finset.mem_singleton_self _)
    have hmult_eq : T₁.mult (.inr (.inr ())) = T₁.f (.inl α₀) := by
      rw [T₁.mult_eq_sum_nonZeroArrows hzc, hattach, Finset.sum_singleton,
        T₁.xVal_eq_adjBigQ_mul_xHatVal, T₁.adjBigQ_inr, one_mul, T₁.xHatVal_eq_f_mul_pathQStar,
        hqstar, mul_one]
    rw [← hmult_eq, hmult_new]
  have hp_α₀ : T₁.pVal (.inr (.inl α₀)) (T₁.arrowEdge (.inl α₀)) = 0 := by
    rw [T₁.pVal_def]; refine Finset.sum_eq_zero fun β _ ↦ False.elim ?_
    have h1 := (T₁.mem_arrowDir.mp β.2).1; rw [hnz_eq, Finset.mem_singleton] at h1
    exact T₁.ne_inr_of_mem_arrowDir β.2 (congrArg Sum.inr h1.symm)
  have hF_α₀ : T₁.arrowF (.inl α₀) = 1 := by rw [T₁.arrowF_def, hf_α₀, hp_α₀]; decide
  have hω : T₁.omega = 1 := by
    rw [T₁.omega_eq_gcd_arrowF, hnz_eq, Finset.gcd_singleton, normalize_eq, hF_α₀]
  have hpRat : T₁.pRat = 1 := h₁.hasPosRho.pRat_eq_one_of_card_vert_eq_one hcardV
  have hprime : T₁.alexPrimeRat = 1 := by
    rw [T₁.alexPrimeRat_def, hω, hnz_eq, Finset.prod_singleton, hF_α₀, pow_one]
    exact inv_mul_cancel₀ ratFunc_X_sub_one_ne_zero
  have hne : (Sum.inl v₀ : _ ⊕ (T.CutArrow (.inl 0) (.inl 1) ⊕ Unit)) ≠ .inr (.inr ()) := by simp
  have hval_new : T₁.valency (.inr (.inr ())) = 1 := T₁.valency_inr _
  have halex : T₁.alexRat = -RatFunc.X := by
    rw [T₁.alexRat_def, hω, pow_one, hzc_eq, Finset.prod_pair hne, hval_v₀, hmult_new, hval_new]
    norm_num; exact ratFunc_X_sub_one_mul_inv_sub_one_inv
  have habs : T₁.absAlexRat = 1 := by
    rw [T₁.absAlexRat_def, hω, pow_one, hzc_eq, Finset.prod_pair hne, hval_v₀, hmult_new, hval_new]
    norm_num; exact mul_inv_cancel₀ ratFunc_X_sub_one_ne_zero
  have hdpp : T₁.alexDoublePrimeRat = -RatFunc.X := by
    rw [T₁.alexDoublePrimeRat_def, halex, hprime, div_one]
  have habs_dpp : T₁.absAlexDoublePrimeRat = 1 := by
    rw [T₁.absAlexDoublePrimeRat_def, habs, hprime, div_one]
  exact ⟨hdpp, by rw [T₁.alexQRat_def, hdpp, hpRat, one_pow, div_one],
    habs_dpp, by rw [T₁.absAlexQRat_def, habs_dpp, hpRat, one_pow, div_one]⟩

theorem enSplitLeft_counterexample515_alexDoublePrimeRat :
    (counterexample515.enSplitLeft counterexample515_adj).alexDoublePrimeRat = -RatFunc.X :=
  enSplitLeft_counterexample515_evals.1

theorem enSplitLeft_counterexample515_alexQRat :
    (counterexample515.enSplitLeft counterexample515_adj).alexQRat = -RatFunc.X :=
  enSplitLeft_counterexample515_evals.2.1

/-- Literal refutation of the unconditioned Lemma 5.15(c) over positive decorated trees. -/
theorem lemma_5_15_c_literal_false :
    ¬ (∀ (V A : Type) [Fintype V] [Fintype A] (T : DecoratedTree V A), T.IsPositive →
      ∀ (v₁ v₂ : V) (hadj : T.graph.Adj (.inl v₁) (.inl v₂)), T.alexDoublePrimeRat =
        T.enSplitWRat s(.inl v₁, .inl v₂) ^ 2 * (T.enSplitLeft hadj).alexDoublePrimeRat *
          (T.enSplitRight hadj).alexDoublePrimeRat) := by
  intro h
  have heq := h _ _ counterexample515 counterexample515_isPositive 0 1 counterexample515_adj
  have hpos₂ := counterexample515.enSplitRight_isPositive counterexample515_isPositive
    counterexample515_adj (by rw [counterexample515_pVal_one]; decide)
  have habs := counterexample515_isPositive.isWeaklyPositive.absAlexDoublePrimeRat_enSplitEdge
    counterexample515_adj
  rw [counterexample515_isPositive.absAlexDoublePrimeRat_eq,
    enSplitLeft_counterexample515_evals.2.2.1, hpos₂.absAlexDoublePrimeRat_eq, mul_one] at habs
  rw [enSplitLeft_counterexample515_alexDoublePrimeRat] at heq
  let R := counterexample515.enSplitWRat s(.inl 0, .inl 1) ^ 2 *
    (counterexample515.enSplitRight counterexample515_adj).alexDoublePrimeRat
  have hcancel : R ≠ 0 := mul_ne_zero (pow_ne_zero 2 (counterexample515.enSplitWRat_ne_zero _))
    hpos₂.alexDoublePrimeRat_ne_zero
  have hmul : 1 * R = (-RatFunc.X) * R := by
    dsimp only [R]; conv_lhs => rw [one_mul, ← habs, heq]
    ring
  have hdeg := congrArg RatFunc.intDegree (mul_right_cancel₀ hcancel hmul)
  simp only [RatFunc.intDegree_one, RatFunc.intDegree_neg, RatFunc.intDegree_X] at hdeg; omega

/-- Literal refutation of the unconditioned Lemma 5.15(d) over positive decorated trees. -/
theorem lemma_5_15_d_literal_false :
    ¬ (∀ (V A : Type) [Fintype V] [Fintype A] (T : DecoratedTree V A), T.IsPositive →
      ∀ (v₁ v₂ : V) (hadj : T.graph.Adj (.inl v₁) (.inl v₂)),
        T.alexQRat = (T.enSplitLeft hadj).alexQRat * (T.enSplitRight hadj).alexQRat) := by
  intro h
  have heq := h _ _ counterexample515 counterexample515_isPositive 0 1 counterexample515_adj
  have hpos₂ := counterexample515.enSplitRight_isPositive counterexample515_isPositive
    counterexample515_adj (by rw [counterexample515_pVal_one]; decide)
  have habs := counterexample515_isPositive.isWeaklyPositive.absAlexQRat_enSplitEdge
    counterexample515_adj
  rw [counterexample515_isPositive.absAlexQRat_eq, enSplitLeft_counterexample515_evals.2.2.2,
    hpos₂.absAlexQRat_eq, one_mul] at habs
  rw [enSplitLeft_counterexample515_alexQRat] at heq
  have hmul : 1 * (counterexample515.enSplitRight counterexample515_adj).alexQRat =
      (-RatFunc.X) * (counterexample515.enSplitRight counterexample515_adj).alexQRat := by
    conv_lhs => rw [one_mul, ← habs, heq]
  have hdeg := congrArg RatFunc.intDegree (mul_right_cancel₀ hpos₂.alexQRat_ne_zero hmul)
  simp only [RatFunc.intDegree_one, RatFunc.intDegree_neg, RatFunc.intDegree_X] at hdeg; omega

end Refutation515CD

/-! ### Theorem 5.16: Membership in `MPol`, factorizations, and exact degrees -/

section Theorem516

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem nat_prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} : p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul]
    rintro (hpa | hps)
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private theorem finset_gcd_mul_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    s.gcd (fun i ↦ f i * k) = s.gcd f * k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    change Nat.gcd (f a * k) (s.gcd f * k) = Nat.gcd (f a) (s.gcd f) * k
    exact Nat.gcd_mul_right _ _ _

private theorem finset_gcd_prod_erase_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) (c : ι → ℕ) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (c i) (c j)) :
    s.gcd (fun i ↦ ∏ j ∈ s.erase i, c j) = 1 := by
  by_cases hzero : ∃ j₀ ∈ s, c j₀ = 0
  · obtain ⟨j₀, hj₀, hcj₀⟩ := hzero
    have hprod1 : (∏ j ∈ s.erase j₀, c j) = 1 := Finset.prod_eq_one fun j hj ↦ by
      have hcp := hcop j₀ hj₀ j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
      rwa [hcj₀, Nat.coprime_zero_left] at hcp
    exact Nat.dvd_one.mp (hprod1 ▸ Finset.gcd_dvd (f := fun i ↦ ∏ j ∈ s.erase i, c j) hj₀)
  · push Not at hzero
    let g := s.gcd (fun i ↦ ∏ j ∈ s.erase i, c j)
    have hg_ne : g ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hs
      have hprod_ne : (∏ j ∈ s.erase i₀, c j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hzero j (Finset.mem_erase.mp hj).2
      exact fun hg0 ↦ hprod_ne (Nat.zero_dvd.mp (hg0 ▸ Finset.gcd_dvd hi₀))
    by_contra hg1
    let p := g.minFac; have hp : p.Prime := Nat.minFac_prime hg1; have hpg := Nat.minFac_dvd g
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨i₁, hi₁, hpi₁⟩ := nat_prime_dvd_finset_prod hp (hpg.trans (Finset.gcd_dvd hi₀))
    have hi₁s : i₁ ∈ s := (Finset.mem_erase.mp hi₁).2
    obtain ⟨i₂, hi₂, hpi₂⟩ := nat_prime_dvd_finset_prod hp (hpg.trans (Finset.gcd_dvd hi₁s))
    exact hp.not_dvd_one ((hcop i₁ hi₁s i₂ (Finset.mem_erase.mp hi₂).2
      (Finset.mem_erase.mp hi₂).1.symm) ▸ Nat.dvd_gcd hpi₁ hpi₂)

private theorem star_cyclotomic_quotient_mem_MPolRatFunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (N d : ℕ) (hN : 0 < N) (hd : 0 < d) (dFun : ι → ℕ)
    (hdFun_pos : ∀ i, 0 < dFun i) (hd_dvd : ∀ i, d ∣ dFun i) (hN_dvd : ∀ i, dFun i ∣ N)
    (hgcd_erase : ∀ i₀ : ι, (Finset.univ.erase i₀).gcd dFun ∣ d) :
    (∏ i : ι, cyclotomicBaseRat N / cyclotomicBaseRat (dFun i)) /
      (cyclotomicBaseRat N / cyclotomicBaseRat d) ^ 2 ∈ MPolRatFunc := by
  let S := N.divisors; let ind : ℕ → ℕ → ℕ := fun m s ↦ if s ∣ m then 0 else 1
  have hquo_poly : ∀ m, 0 < m → m ∣ N → cyclotomicBaseRat N / cyclotomicBaseRat m =
      algebraMap ℚ[X] (RatFunc ℚ) (∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ ind m s) := by
    intro m hm hmn
    have hbase := congrArg (algebraMap ℚ[X] (RatFunc ℚ))
      (cyclotomicBase_eq_mul_prod_cyclotomic_of_dvd hm hN hmn)
    rw [map_mul, ← cyclotomicBaseRat_def, ← cyclotomicBaseRat_def] at hbase
    have hdiff : S \ m.divisors = S.filter (fun s ↦ ¬ s ∣ m) := by
      ext s; simp only [S, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨hs, hnm⟩ ↦ ⟨hs, fun hsm ↦ hnm ⟨hsm, hm.ne'⟩⟩,
        fun ⟨hs, hnsm⟩ ↦ ⟨hs, fun hm' ↦ hnsm hm'.1⟩⟩
    have hprod_eq : (∏ s ∈ S \ m.divisors, Polynomial.cyclotomic s ℚ) =
        ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ ind m s := by
      rw [hdiff, Finset.prod_filter]
      exact Finset.prod_congr rfl fun s _ ↦ by dsimp only [ind]; split_ifs <;> simp
    rw [hprod_eq] at hbase
    exact div_eq_of_eq_mul (cyclotomicBaseRat_ne_zero hm) (by rw [mul_comm, hbase])
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hle : ∀ s ∈ S, 2 * ind d s ≤ ∑ i : ι, ind (dFun i) s := by
    intro s _; by_cases hsd : s ∣ d
    · simp [ind, hsd]
    · have hind_d : ind d s = 1 := ite_eq_right_iff.mpr fun h ↦ (hsd h).elim
      have hex₁ : ∃ i₀ : ι, ¬ s ∣ dFun i₀ := by
        by_contra! hall; obtain ⟨i₁⟩ := hne_ι
        exact hsd ((Finset.dvd_gcd fun j _ ↦ hall j).trans (hgcd_erase i₁))
      obtain ⟨i₀, hi₀⟩ := hex₁
      have hex₂ : ∃ i₁ ∈ Finset.univ.erase i₀, ¬ s ∣ dFun i₁ := by
        by_contra! hall; exact hsd ((Finset.dvd_gcd fun j hj ↦ hall j hj).trans (hgcd_erase i₀))
      obtain ⟨i₁, hi₁, hi₁_not⟩ := hex₂
      have hpair : 2 ≤ ∑ i ∈ ({i₀, i₁} : Finset ι), ind (dFun i) s := by
        rw [Finset.sum_pair (Finset.mem_erase.mp hi₁).1.symm]
        have h0 : ind (dFun i₀) s = 1 := ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim
        have h1 : ind (dFun i₁) s = 1 := ite_eq_right_iff.mpr fun h ↦ (hi₁_not h).elim
        omega
      have := Finset.sum_le_sum_of_subset (f := fun i ↦ ind (dFun i) s)
        (Finset.subset_univ {i₀, i₁}); omega
  let countN : ℕ → ℕ := fun s ↦ ∑ i : ι, ind (dFun i) s; let countD : ℕ → ℕ := fun s ↦ 2 * ind d s
  let Num : ℚ[X] := ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ countN s
  let Den : ℚ[X] := ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ countD s
  let H : ℚ[X] := ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ (countN s - countD s)
  have hH_mem : H ∈ MPol :=
    prod_mem_MPol S _ fun s hs ↦ pow_mem_MPol (cyclotomic_mem_MPol (Nat.pos_of_mem_divisors hs)) _
  have hNDH : Num = Den * H := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s hs ↦ by rw [← pow_add, Nat.add_sub_of_le (hle s hs)]
  have hDen_ne : algebraMap ℚ[X] (RatFunc ℚ) Den ≠ 0 := RatFunc.algebraMap_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (Polynomial.cyclotomic_ne_zero s ℚ))
  have hNum_eq : (∏ i : ι, cyclotomicBaseRat N / cyclotomicBaseRat (dFun i)) =
      algebraMap ℚ[X] (RatFunc ℚ) Num := by
    simp_rw [fun i ↦ hquo_poly (dFun i) (hdFun_pos i) (hN_dvd i), ← map_prod, Num]
    congr 1; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ ind (dFun i) s) _
  have hDen_eq : (cyclotomicBaseRat N / cyclotomicBaseRat d) ^ 2 =
      algebraMap ℚ[X] (RatFunc ℚ) Den := by
    rw [hquo_poly d hd (dvd_trans (hd_dvd (Classical.arbitrary ι)) (hN_dvd _)), ← map_pow]
    congr 1; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun s _ ↦ by dsimp only [countD]; rw [← pow_mul, mul_comm _ 2]
  rw [mem_MPolRatFunc_iff]; refine ⟨H, hH_mem, ?_⟩
  rw [hNum_eq, hDen_eq, hNDH, map_mul, mul_div_cancel_left₀ _ hDen_ne]

private theorem one_vert_xVal_inl [DecidableEq A] (T : DecoratedTree V A) {v₀ : V}
    (hsub : Subsingleton V) (h_adj : ∀ γ : A, T.graph.Adj (.inl v₀) (.inr γ)) (β : A) :
    T.xVal (.inl v₀) β Sum.inl_ne_inr = T.f β * ∏ γ ∈ Finset.univ.erase β, T.adjDec (h_adj γ) := by
  classical
  have hnb : (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₀) z } |
      z.1 ≠ .inr β }).toFinset = (Finset.univ.erase β).image (fun γ ↦ ⟨.inr γ, h_adj γ⟩) := by
    ext ⟨z, hz⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hne ↦ ?_, fun ⟨γ, hne, heq⟩ ↦ ?_⟩
    · rcases z with w | γ
      · exact (hz.ne (congrArg Sum.inl (Subsingleton.elim v₀ w))).elim
      · exact ⟨γ, fun heq ↦ hne (congrArg Sum.inr heq), rfl⟩
    · have hzv : z = .inr γ := (congrArg Subtype.val heq).symm
      rw [hzv]; exact Sum.inr_injective.ne hne
  have hnil : ¬(T.uniquePath (.inl v₀) (.inr β)).Nil :=
    SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
  have hsnd : (T.uniquePath (.inl v₀) (.inr β)).snd = .inr β := by
    rw [T.uniquePath_adj (h_adj β), SimpleGraph.Walk.snd_cons]
  have hcongr : T.adjBigQ ((T.uniquePath (.inl v₀) (.inr β)).adj_snd hnil) = T.adjBigQ (h_adj β) :=
    (show ∀ (z : V ⊕ A) (hz : T.graph.Adj (.inl v₀) z), z = .inr β →
      T.adjBigQ hz = T.adjBigQ (h_adj β) from by rintro z hz rfl; rfl) _ _ hsnd
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, hcongr, T.adjBigQ_def, hnb,
    Finset.prod_image (fun _ _ _ _ heq ↦ Sum.inr.inj (congrArg Subtype.val heq)),
    T.xHatVal_eq_f_mul_pathQStar, T.uniquePath_adj (h_adj β), T.pathQStar_adj (h_adj β),
    mul_one, mul_comm]

private theorem one_vert_xVal_inr [DecidableEq A] (T : DecoratedTree V A) {v₀ : V}
    (hsub : Subsingleton V) (h_adj : ∀ γ : A, T.graph.Adj (.inl v₀) (.inr γ))
    (α β : A) (hne : (Sum.inr α : V ⊕ A) ≠ .inr β) :
    T.xVal (.inr α) β hne = T.f β * ∏ γ ∈ (Finset.univ.erase α).erase β, T.adjDec (h_adj γ) := by
  classical
  have hwalk := T.uniquePath_cons_cons_nil (h_adj α).symm (h_adj β) hne
  have hIoo : Finset.Ioo 0
      (SimpleGraph.Walk.cons (h_adj α).symm (.cons (h_adj β) .nil)).length = {1} := by
    ext i; simp [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega
  have hnb : (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₀) z } |
      s(.inl v₀, z.1) ∉ (SimpleGraph.Walk.cons (h_adj α).symm
        (.cons (h_adj β) .nil)).edges }).toFinset =
      ((Finset.univ.erase α).erase β).image (fun γ ↦ ⟨.inr γ, h_adj γ⟩) := by
    ext ⟨z, hz⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    rcases z with w | γ
    · exact ⟨fun _ ↦ (hz.ne (congrArg Sum.inl (Subsingleton.elim v₀ w))).elim,
        fun ⟨_, _, heq⟩ ↦ by cases heq⟩
    · simp only [Subtype.mk.injEq, Sum.inr.injEq, Sym2.eq_iff, Sum.inr_ne_inl, Sum.inl_ne_inr,
        false_and, true_and, or_false, false_or, ne_eq, exists_eq_right]
      exact and_comm
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul, T.xHatVal_eq_f_mul_pathQStar,
    hwalk, T.pathQStar_def, hIoo, Finset.prod_singleton,
    show (SimpleGraph.Walk.cons (h_adj α).symm (.cons (h_adj β) .nil)).getVert 1 = .inl v₀ from rfl,
    T.pathBigQ_eq_prod_neighbors, hnb,
    Finset.prod_image (fun _ _ _ _ heq ↦ Sum.inr.inj (congrArg Subtype.val heq))]

private theorem one_vert_pVal_inr [DecidableEq A] (T : DecoratedTree V A) {v₀ : V}
    (hsub : Subsingleton V) (h_adj : ∀ γ : A, T.graph.Adj (.inl v₀) (.inr γ)) (β : A) :
    T.pVal (.inr β) (T.arrowEdge β) = ∑ γ ∈ T.nonZeroArrows.erase β,
      T.f γ * ∏ δ ∈ (Finset.univ.erase β).erase γ, T.adjDec (h_adj δ) := by
  have hdir : T.arrowDir (.inr β) (T.arrowEdge β) = T.nonZeroArrows.erase β := by
    ext γ; rw [T.mem_arrowDir, Finset.mem_erase]
    refine ⟨fun ⟨hγ, hm⟩ ↦ ⟨fun h ↦ ?_, hγ⟩, fun ⟨hne, hγ⟩ ↦ ⟨hγ, ?_⟩⟩
    · subst h; rw [T.uniquePath_self] at hm; exact List.not_mem_nil hm
    · have hnil : ¬(T.uniquePath (.inr β) (.inr γ)).Nil :=
        SimpleGraph.Walk.not_nil_of_ne (Sum.inr_injective.ne hne.symm)
      have hsnd := T.adj_inr_iff.mp ((T.uniquePath (.inr β) (.inr γ)).adj_snd hnil)
      have hm : s(.inr β, (T.uniquePath (.inr β) (.inr γ)).snd) ∈
          (T.uniquePath (.inr β) (.inr γ)).edges :=
        (T.uniquePath (.inr β) (.inr γ)).edge_firstDart hnil ▸
          List.mem_map_of_mem ((T.uniquePath (.inr β) (.inr γ)).firstDart_mem_darts hnil)
      rwa [hsnd, ← T.arrowEdge_def] at hm
  have hgen : ∀ (S₁ S₂ : Finset A) (h1 : ∀ γ ∈ S₁, Sum.inr β ≠ .inr γ)
      (h2 : ∀ γ ∈ S₂, Sum.inr β ≠ .inr γ), S₁ = S₂ →
      (∑ γ ∈ S₁.attach, T.xHatVal (.inr β) γ.1 (h1 γ.1 γ.2)) =
        ∑ γ ∈ S₂.attach, T.xHatVal (.inr β) γ.1 (h2 γ.1 γ.2) := by rintro _ _ _ _ rfl; rfl
  rw [T.pVal_def, hgen _ _ (fun _ hγ ↦ T.ne_inr_of_mem_arrowDir hγ)
    (fun _ hγ h ↦ (Finset.mem_erase.mp hγ).1 (Sum.inr.inj h).symm) hdir,
    ← Finset.sum_attach (T.nonZeroArrows.erase β)
      (fun γ ↦ T.f γ * ∏ δ ∈ (Finset.univ.erase β).erase γ, T.adjDec (h_adj δ))]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hne : (Sum.inr β : V ⊕ A) ≠ .inr γ.1 :=
    Sum.inr_injective.ne (Finset.mem_erase.mp γ.2).1.symm
  rw [← one_vert_xVal_inr T hsub h_adj β γ.1 hne,
    T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul]

private theorem one_vert_arrowF_eq_edgeRho (T : DecoratedTree V A) {v₀ : V}
    (h_adj : ∀ γ : A, T.graph.Adj (.inl v₀) (.inr γ)) {γ : A} (hγ : γ ∈ T.nonZeroArrows) :
    T.arrowF γ = T.edgeRho (T.arrowEdge γ) := by
  have hdir : T.arrowDir (.inl v₀) s(.inl v₀, .inr γ) = {γ} := by
    ext β; simp only [T.mem_arrowDir, Finset.mem_singleton]
    refine ⟨fun ⟨_, hm⟩ ↦ ?_, by
      rintro rfl; refine ⟨hγ, ?_⟩
      rw [T.uniquePath_adj (h_adj β), SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self⟩
    have hsupp := (T.uniquePath (.inl v₀) (.inr β)).snd_mem_support_of_mem_edges hm
    rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hsupp with h1 | h2
    · exact (Sum.inl_ne_inr h1.symm).elim
    · exact Sum.inr_injective h2.symm
  have hattach : (T.arrowDir (.inl v₀) s(.inl v₀, .inr γ)).attach =
      {⟨γ, hdir ▸ Finset.mem_singleton_self γ⟩} := by
    ext ⟨β, hβ⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [hdir, Finset.mem_singleton] at hβ; exact hβ
  have hed : T.arrowEdge γ = s(.inl v₀, .inr γ) := by
    rw [T.arrowEdge_def, T.adj_inr_iff.mp (h_adj γ).symm, Sym2.eq_swap]
  have hpv : T.pVal (.inl v₀) (T.arrowEdge γ) = T.f γ := by
    rw [hed, T.pVal_def, hattach, Finset.sum_singleton, T.xHatVal_eq_f_mul_pathQStar,
      T.uniquePath_adj (h_adj γ), T.pathQStar_adj (h_adj γ), mul_one]
  have hedge : T.arrowEdge γ = s(.inr γ, .inl v₀) := hed.trans Sym2.eq_swap
  rw [hedge, T.edgeRho_mk, ← hedge, hpv, T.arrowF_def, Int.gcd_comm]

private theorem one_vert_gcd_erase [DecidableEq A] (T : DecoratedTree V A) (h : T.IsWeaklyPositive)
    {v₀ : V} (hsub : Subsingleton V) (h_adj : ∀ γ : A, T.graph.Adj (.inl v₀) (.inr γ))
    (hA2 : 2 ≤ Fintype.card A) (dFun : A → ℕ)
    (hdFun_def : ∀ γ, dFun γ = if γ ∈ T.nonZeroArrows then T.arrowF γ else (T.mult (.inr γ)).natAbs)
    (hdFun_dvd_N : ∀ γ, dFun γ ∣ (T.mult (.inl v₀)).natAbs) (γ₀ : A) :
    (Finset.univ.erase γ₀).gcd dFun ∣ T.omega := by
  let qFun : A → ℤ := fun γ ↦ T.adjDec (h_adj γ)
  have hq_nat_cop : ∀ γ₁ γ₂ : A, γ₁ ≠ γ₂ → Nat.Coprime (qFun γ₁).natAbs (qFun γ₂).natAbs :=
    fun γ₁ γ₂ hne ↦ T.gcd_adjDec_eq_one (h_adj γ₁) (h_adj γ₂) (Sum.inr_injective.ne hne)
  let a : ℤ := ∏ α ∈ T.zeroArrows, qFun α
  let b : ℤ := ∑ β ∈ T.nonZeroArrows, T.f β * ∏ β' ∈ T.nonZeroArrows.erase β, qFun β'
  have hmult_v₀_eq : T.mult (.inl v₀) = a * b := by
    have hterm : ∀ β ∈ T.nonZeroArrows, T.f β * (∏ γ ∈ Finset.univ.erase β, qFun γ) =
        a * (T.f β * ∏ β' ∈ T.nonZeroArrows.erase β, qFun β') := fun β hβ ↦ by
      have hpart : Finset.univ.erase β = T.zeroArrows ∪ T.nonZeroArrows.erase β := by
        ext γ; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          T.mem_zeroArrows, T.mem_nonZeroArrows]
        have : T.f γ = 0 → γ ≠ β := fun h0 heq ↦ T.mem_nonZeroArrows.mp hβ (heq ▸ h0)
        tauto
      have hdisj : Disjoint T.zeroArrows (T.nonZeroArrows.erase β) := Finset.disjoint_left.mpr
        fun _ h1 h2 ↦ T.mem_nonZeroArrows.mp (Finset.mem_erase.mp h2).2 (T.mem_zeroArrows.mp h1)
      rw [hpart, Finset.prod_union hdisj]; dsimp only [a]; ring
    have hsum : (∑ α ∈ T.nonZeroArrows.attach, T.xVal (.inl v₀) α.1
          (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows (T.isZeroCell_inl v₀) α.2)) =
        ∑ β ∈ T.nonZeroArrows, T.f β * ∏ γ ∈ Finset.univ.erase β, qFun γ := by
      rw [← Finset.sum_attach T.nonZeroArrows (fun β ↦ T.f β * ∏ γ ∈ Finset.univ.erase β, qFun γ)]
      exact Finset.sum_congr rfl fun β _ ↦ one_vert_xVal_inl T hsub h_adj β.1
    rw [T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inl v₀), hsum, Finset.sum_congr rfl hterm,
      ← Finset.mul_sum]
  let s := (Finset.univ.erase γ₀).gcd dFun
  by_cases hγ₀ : γ₀ ∈ T.nonZeroArrows
  · have hs_dvd_f_ne : ∀ β ∈ T.nonZeroArrows.erase γ₀, s ∣ (T.f β).natAbs := fun β hβ ↦
      (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hβ).1, Finset.mem_univ β⟩)).trans
        (by rw [hdFun_def, ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_erase.mp hβ).2).elim,
          T.arrowF_def]; exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _))
    have hs_dvd_b : s ∣ b.natAbs := by
      by_cases hz_ne : T.zeroArrows.Nonempty
      · have hdvd_all : ∀ α ∈ T.zeroArrows,
            s ∣ (∏ α' ∈ T.zeroArrows.erase α, (qFun α').natAbs) * b.natAbs := fun α hα ↦ by
          have hα_mem : α ∈ Finset.univ.erase γ₀ := Finset.mem_erase.mpr
            ⟨fun h ↦ T.mem_nonZeroArrows.mp hγ₀ (h ▸ T.mem_zeroArrows.mp hα), Finset.mem_univ α⟩
          have hdvd1 : s ∣ dFun α := Finset.gcd_dvd hα_mem
          have hdFun_α : dFun α = (T.mult (.inr α)).natAbs :=
            (hdFun_def α).trans <| ite_eq_right_iff.mpr fun hm ↦
              (T.mem_nonZeroArrows.mp hm (T.mem_zeroArrows.mp hα)).elim
          have hmul_inl := T.mult_inl_eq_adjDec_mul_mult_inr (h_adj α) hα
          have hq_ne : qFun α ≠ 0 := fun h0 ↦ by
            have := h.mult_inl_pos v₀
            have hmul' : T.mult (.inl v₀) = qFun α * T.mult (.inr α) := hmul_inl
            rw [hmul', h0, zero_mul] at this
            omega
          have ha_eq : a = qFun α * ∏ α' ∈ T.zeroArrows.erase α, qFun α' :=
            (Finset.mul_prod_erase T.zeroArrows qFun hα).symm
          have hmult_α : T.mult (.inr α) = (∏ α' ∈ T.zeroArrows.erase α, qFun α') * b :=
            mul_left_cancel₀ hq_ne <| by rw [← hmul_inl, hmult_v₀_eq, ha_eq, mul_assoc]
          rw [hdFun_α, hmult_α, Int.natAbs_mul] at hdvd1; simpa [Int.natAbs_prod] using hdvd1
        have hdvd_gcd := Finset.dvd_gcd hdvd_all
        rwa [finset_gcd_mul_right, finset_gcd_prod_erase_eq_one T.zeroArrows hz_ne
          (fun α ↦ (qFun α).natAbs) (fun i _ j _ hij ↦ hq_nat_cop i j hij), one_mul]
          at hdvd_gcd
      · rw [Finset.not_nonempty_iff_eq_empty] at hz_ne
        have hN_eq_b : (T.mult (.inl v₀)).natAbs = b.natAbs := by
          rw [hmult_v₀_eq, show a = 1 from by simp [a, hz_ne], one_mul]
        have hne_er : (T.nonZeroArrows.erase γ₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hγ₀]
          have hnz_univ : T.nonZeroArrows = Finset.univ := by
            ext γ; simp [T.mem_nonZeroArrows, ← T.mem_zeroArrows, hz_ne]
          rw [hnz_univ, Finset.card_univ]; omega
        obtain ⟨β₂, hβ₂⟩ := hne_er
        exact (Finset.gcd_dvd (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hβ₂).1, Finset.mem_univ β₂⟩)).trans
          ((hdFun_dvd_N β₂).trans (hN_eq_b ▸ dvd_refl _))
    have hs_dvd_fγ₀ : s ∣ (T.f γ₀).natAbs := by
      by_cases hnz_single : T.nonZeroArrows.erase γ₀ = ∅
      · have hnz_eq : T.nonZeroArrows = {γ₀} := by
          ext β; rw [Finset.mem_singleton]; exact ⟨fun hβ ↦ by_contra fun hne ↦
            Finset.notMem_empty β (hnz_single ▸ Finset.mem_erase.mpr ⟨hne, hβ⟩), (· ▸ hγ₀)⟩
        rwa [show b = T.f γ₀ from by simp [b, hnz_eq]] at hs_dvd_b
      · have hne_er := Finset.nonempty_iff_ne_empty.mpr hnz_single
        have hsum_split : b = T.f γ₀ * ∏ β' ∈ T.nonZeroArrows.erase γ₀, qFun β' +
            ∑ β ∈ T.nonZeroArrows.erase γ₀, T.f β * ∏ β' ∈ T.nonZeroArrows.erase β, qFun β' :=
          (Finset.add_sum_erase T.nonZeroArrows
            (fun β ↦ T.f β * ∏ β' ∈ T.nonZeroArrows.erase β, qFun β') hγ₀).symm
        have hsZ_dvd_term := (dvd_add_left (Finset.dvd_sum fun β hβ ↦ dvd_mul_of_dvd_left
          (Int.ofNat_dvd_left.mpr (hs_dvd_f_ne β hβ)) _)).mp
          (hsum_split ▸ Int.ofNat_dvd_left.mpr hs_dvd_b)
        have hs_dvd_M₁ : s ∣ (∏ β' ∈ T.nonZeroArrows.erase γ₀, (qFun β').natAbs) *
            (T.f γ₀).natAbs := by
          have h := Int.ofNat_dvd_left.mp hsZ_dvd_term
          rwa [Int.natAbs_mul, Int.natAbs_prod, mul_comm] at h
        have hs_dvd_prod_a : ∀ β ∈ T.nonZeroArrows.erase γ₀,
            s ∣ (a.natAbs * (∏ δ ∈ (T.nonZeroArrows.erase γ₀).erase β, (qFun δ).natAbs)) *
              (T.f γ₀).natAbs := fun β hβ ↦ by
          have hβ_mem : β ∈ Finset.univ.erase γ₀ :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hβ).1, Finset.mem_univ β⟩
          have hβnz := (Finset.mem_erase.mp hβ).2
          have hs_dvd_F : s ∣ T.arrowF β := (Finset.gcd_dvd hβ_mem).trans
            (by rw [hdFun_def, ite_eq_left_iff.mpr fun hn ↦ (hn hβnz).elim])
          have hp_split : T.pVal (.inr β) (T.arrowEdge β) =
              T.f γ₀ * ∏ δ ∈ (Finset.univ.erase β).erase γ₀, qFun δ +
                ∑ γ ∈ (T.nonZeroArrows.erase β).erase γ₀,
                  T.f γ * ∏ δ ∈ (Finset.univ.erase β).erase γ, qFun δ := by
            rw [one_vert_pVal_inr T hsub h_adj β]
            exact (Finset.add_sum_erase (T.nonZeroArrows.erase β)
              (fun γ ↦ T.f γ * ∏ δ ∈ (Finset.univ.erase β).erase γ, qFun δ)
              (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hβ).1.symm, hγ₀⟩)).symm
          have hs_dvd_pVal : (s : ℤ) ∣ T.pVal (.inr β) (T.arrowEdge β) :=
            (Int.ofNat_dvd.mpr hs_dvd_F).trans
              (by rw [T.arrowF_def]; exact Int.gcd_dvd_right _ _)
          rw [hp_split] at hs_dvd_pVal
          have hsZ_term0 := (dvd_add_left (Finset.dvd_sum fun γ hγ ↦ by
            have h1 := Finset.mem_erase.mp hγ
            exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr (hs_dvd_f_ne γ
              (Finset.mem_erase.mpr ⟨h1.1, (Finset.mem_erase.mp h1.2).2⟩))) _)).mp hs_dvd_pVal
          have hpart_δ : (Finset.univ.erase β).erase γ₀ =
              T.zeroArrows ∪ (T.nonZeroArrows.erase γ₀).erase β := by
            ext δ; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              T.mem_zeroArrows, T.mem_nonZeroArrows]
            have h1 : T.f δ = 0 → δ ≠ γ₀ := fun h0 heq ↦ T.mem_nonZeroArrows.mp hγ₀ (heq ▸ h0)
            have h2 : T.f δ = 0 → δ ≠ β := fun h0 heq ↦ T.mem_nonZeroArrows.mp hβnz (heq ▸ h0)
            tauto
          have hdisj_δ : Disjoint T.zeroArrows ((T.nonZeroArrows.erase γ₀).erase β) :=
            Finset.disjoint_left.mpr fun _ h1 h2 ↦ T.mem_nonZeroArrows.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2 (T.mem_zeroArrows.mp h1)
          rw [hpart_δ, Finset.prod_union hdisj_δ] at hsZ_term0
          simpa [a, Int.natAbs_mul, Int.natAbs_prod, mul_assoc, mul_left_comm, mul_comm] using
            Int.ofNat_dvd_left.mp hsZ_term0
        have hs_dvd_M₂ : s ∣ a.natAbs * (T.f γ₀).natAbs := by
          have hgcd := Finset.dvd_gcd hs_dvd_prod_a
          rwa [finset_gcd_mul_right, Finset.gcd_congr rfl (fun _ _ ↦ mul_comm _ _),
            finset_gcd_mul_right, finset_gcd_prod_erase_eq_one (T.nonZeroArrows.erase γ₀) hne_er
              (fun δ ↦ (qFun δ).natAbs) (fun i _ j _ hij ↦ hq_nat_cop i j hij),
            one_mul] at hgcd
        have hcop_M : Nat.Coprime (∏ β' ∈ T.nonZeroArrows.erase γ₀, (qFun β').natAbs)
            a.natAbs := by
          simp only [a, Int.natAbs_prod]
          exact Nat.Coprime.prod_left fun β hβ ↦ Nat.Coprime.prod_right fun α hα ↦
            hq_nat_cop β α fun heq ↦
              T.mem_nonZeroArrows.mp (Finset.mem_erase.mp hβ).2 (heq ▸ T.mem_zeroArrows.mp hα)
        have hdvd_gcd := Nat.dvd_gcd hs_dvd_M₁ hs_dvd_M₂
        rwa [Nat.gcd_mul_right, hcop_M.gcd_eq_one, one_mul] at hdvd_gcd
    rw [T.omega_def]; refine Finset.dvd_gcd fun β hβ ↦ ?_
    by_cases hβγ : β = γ₀
    · subst hβγ; exact hs_dvd_fγ₀
    · exact hs_dvd_f_ne β (Finset.mem_erase.mpr ⟨hβγ, hβ⟩)
  · rw [T.omega_eq_gcd_arrowF]; refine Finset.dvd_gcd fun β hβ ↦
      (Finset.gcd_dvd (Finset.mem_erase.mpr
        ⟨fun (heq : β = γ₀) ↦ hγ₀ (heq ▸ hβ), Finset.mem_univ β⟩)).trans
        (by rw [hdFun_def, ite_eq_left_iff.mpr fun hn ↦ (hn hβ).elim])

private theorem absAlexQRat_mem_MPolRatFunc_of_card_vert_eq_one (T : DecoratedTree V A)
    (h : T.IsWeaklyPositive) (hcard : Fintype.card V = 1) : T.absAlexQRat ∈ MPolRatFunc := by
  classical
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hneV : Nonempty V := ⟨v₀⟩
  have h_adj : ∀ γ : A, T.graph.Adj (.inl v₀) (.inr γ) := fun γ ↦ by
    obtain ⟨w, hw⟩ := T.arrowNeighbor_eq_inl_of_nonempty γ
    rw [Subsingleton.elim w v₀] at hw; exact (hw ▸ T.arrowNeighbor_adj γ).symm
  have hpRat1 : T.pRat = 1 := h.hasPosRho.pRat_eq_one_of_card_vert_eq_one hcard
  have hval_v₀ := one_vert_valency_eq_card_arrows T hcard v₀
  have hzc_eq : T.zeroCells = insert (.inl v₀) (T.zeroArrows.image Sum.inr) := by
    ext x; rw [T.mem_zeroCells, Finset.mem_insert, Finset.mem_image]
    rcases x with v | α <;> simp [hv₀, T.isZeroCell_inr]
  have hv₀_not : (.inl v₀ : V ⊕ A) ∉ T.zeroArrows.image Sum.inr := by
    rw [Finset.mem_image]; rintro ⟨α, _, h0⟩; cases h0
  by_cases hA_card1 : Fintype.card A = 1
  · obtain ⟨β₀, hβ₀⟩ := Fintype.card_eq_one_iff.mp hA_card1
    obtain ⟨β₁, hβ₁⟩ := h.nonZeroArrows_nonempty; rw [hβ₀ β₁] at hβ₁
    have hnz_eq : T.nonZeroArrows = {β₀} := by ext β; simp [hβ₀ β, hβ₁]
    have hzc1 : T.zeroCells = {.inl v₀} := by
      have hz0 : T.zeroArrows = ∅ := by
        ext β; rw [T.mem_zeroArrows, hβ₀ β]; simpa [T.mem_nonZeroArrows] using hβ₁
      simp [hzc_eq, hz0]
    have hp_β₀ : T.pVal (.inr β₀) (T.arrowEdge β₀) = 0 := by
      rw [T.pVal_def]; refine Finset.sum_eq_zero fun γ _ ↦ False.elim ?_
      have hγ := (T.mem_arrowDir.mp γ.2).1; rw [hnz_eq, Finset.mem_singleton] at hγ
      exact T.ne_inr_of_mem_arrowDir γ.2 (congrArg Sum.inr hγ.symm)
    have hF_β₀ : T.arrowF β₀ = (T.f β₀).natAbs := by rw [T.arrowF_def, hp_β₀, Int.gcd_zero_right]
    have hω_eq : T.omega = T.arrowF β₀ := by
      rw [T.omega_eq_gcd_arrowF, hnz_eq, Finset.gcd_singleton, normalize_eq]
    have hmult_v₀ : T.mult (.inl v₀) = T.f β₀ := by
      have hattach : T.nonZeroArrows.attach = {⟨β₀, hβ₁⟩} := by ext ⟨β, _⟩; simp [hβ₀ β]
      have hemp : (Finset.univ.erase β₀ : Finset A) = ∅ := by ext γ; simp [hβ₀ γ]
      rw [T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inl v₀), hattach, Finset.sum_singleton,
        one_vert_xVal_inl T hsub h_adj β₀, hemp, Finset.prod_empty, mul_one]
    have hval1 : (T.valency (.inl v₀) : ℤ) - 2 = -1 := by rw [hval_v₀, hA_card1]; norm_num
    have hω_ne := cyclotomicBaseRat_ne_zero h.one_le_omega
    have habs : T.absAlexRat = 1 := by
      rw [T.absAlexRat_def, hzc1, Finset.prod_singleton, hmult_v₀, ← hF_β₀, ← hω_eq,
        hval1, zpow_neg_one, ← cyclotomicBaseRat_eq]; exact mul_inv_cancel₀ hω_ne
    have hprime : T.alexPrimeRat = 1 := by
      rw [T.alexPrimeRat_def, hnz_eq, Finset.prod_singleton, ← hω_eq, ← cyclotomicBaseRat_eq]
      exact inv_mul_cancel₀ hω_ne
    rw [T.absAlexQRat_def, T.absAlexDoublePrimeRat_def, habs, hprime, hpRat1, div_one, one_pow,
      div_one]; exact one_mem_MPolRatFunc
  · have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨h.nonZeroArrows_nonempty.choose⟩
    have hA2 : 2 ≤ Fintype.card A := by omega
    let N : ℕ := (T.mult (.inl v₀)).natAbs
    have hN_pos : 0 < N := Int.natAbs_pos.mpr (h.mult_inl_pos v₀).ne'
    let dFun : A → ℕ := fun γ ↦ if γ ∈ T.nonZeroArrows then T.arrowF γ else (T.mult (.inr γ)).natAbs
    have hnot_mem_z : ∀ {γ}, γ ∉ T.nonZeroArrows → γ ∈ T.zeroArrows := fun hγ ↦
      T.mem_zeroArrows.mpr (by simpa [T.mem_nonZeroArrows] using hγ)
    have hdFun_pos : ∀ γ : A, 0 < dFun γ := fun γ ↦ by
      dsimp only [dFun]; split_ifs with hγ
      · exact T.arrowF_pos hγ
      · exact Int.natAbs_pos.mpr (h.mult_inr_ne_zero (hnot_mem_z hγ))
    have hω_dvd_dFun : ∀ γ : A, T.omega ∣ dFun γ := fun γ ↦ by
      dsimp only [dFun]; split_ifs with hγ
      · rw [T.omega_eq_gcd_arrowF]; exact Finset.gcd_dvd hγ
      · refine Int.ofNat_dvd_left.mp ?_
        rw [T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inr.mpr (hnot_mem_z hγ))]
        refine Finset.dvd_sum fun β _ ↦ ?_; rw [one_vert_xVal_inr T hsub h_adj γ β.1]
        have hω_dvd : T.omega ∣ (T.f β.1).natAbs := by rw [T.omega_def]; exact Finset.gcd_dvd β.2
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hω_dvd) _
    have hdFun_dvd_N : ∀ γ : A, dFun γ ∣ N := fun γ ↦ by
      dsimp only [dFun]; split_ifs with hγ
      · rw [one_vert_arrowF_eq_edgeRho T h_adj hγ]
        have hv₀_mem : Sum.inl v₀ ∈ T.arrowEdge γ := by
          rw [T.arrowEdge_def, T.adj_inr_iff.mp (h_adj γ).symm]; exact Sym2.mem_mk_right _ _
        exact Int.ofNat_dvd_left.mp (T.edgeRho_dvd_mult (T.arrowEdge_mem_edgeSet γ) hv₀_mem)
      · exact Int.natAbs_dvd_natAbs.mpr ⟨T.adjDec (h_adj γ), by
          rw [T.mult_inl_eq_adjDec_mul_mult_inr (h_adj γ) (hnot_mem_z hγ), mul_comm]⟩
    have hmem_star := star_cyclotomic_quotient_mem_MPolRatFunc hA2 N T.omega hN_pos h.one_le_omega
      dFun hdFun_pos hω_dvd_dFun hdFun_dvd_N
      (one_vert_gcd_erase T h hsub h_adj hA2 dFun (fun _ ↦ rfl) hdFun_dvd_N)
    have hprod_dFun : (∏ γ : A, cyclotomicBaseRat (dFun γ)) =
        (∏ α ∈ T.zeroArrows, cyclotomicBaseRat (T.mult (.inr α)).natAbs) *
          (∏ β ∈ T.nonZeroArrows, cyclotomicBaseRat (T.arrowF β)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset A))
        (p := fun γ ↦ γ ∈ T.nonZeroArrows) (f := fun γ ↦ cyclotomicBaseRat (dFun γ)), mul_comm,
        show Finset.univ.filter (fun γ ↦ γ ∈ T.nonZeroArrows) = T.nonZeroArrows from by ext; simp,
        show Finset.univ.filter (fun γ ↦ γ ∉ T.nonZeroArrows) = T.zeroArrows from by
          ext; simp [T.mem_zeroArrows, T.mem_nonZeroArrows]]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun α hα ↦ by
        dsimp only [dFun]
        exact congrArg cyclotomicBaseRat (ite_eq_right_iff.mpr fun hm ↦
          (T.mem_nonZeroArrows.mp hm (T.mem_zeroArrows.mp hα)).elim))
        (Finset.prod_congr rfl fun β hβ ↦ by
          dsimp only [dFun]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hβ).elim])
    have hzc_prod : (∏ x ∈ T.zeroCells,
        (cyclotomicBaseRat (T.mult x).natAbs) ^ ((T.valency x : ℤ) - 2)) =
        (cyclotomicBaseRat N) ^ ((Fintype.card A : ℤ) - 2) *
          (∏ α ∈ T.zeroArrows, cyclotomicBaseRat (T.mult (.inr α)).natAbs)⁻¹ := by
      rw [hzc_eq, Finset.prod_insert hv₀_not, hval_v₀,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h), ← Finset.prod_inv_distrib]
      congr 1; exact Finset.prod_congr rfl fun α _ ↦ by rw [T.valency_inr]; norm_num
    have hN_pow : (cyclotomicBaseRat N) ^ ((Fintype.card A : ℤ) - 2) =
        (cyclotomicBaseRat N) ^ Fintype.card A / (cyclotomicBaseRat N) ^ 2 := by
      have hsub' : ((Fintype.card A : ℤ) - 2) = ((Fintype.card A - 2 : ℕ) : ℤ) := by omega
      rw [hsub', zpow_natCast, eq_div_iff (pow_ne_zero 2 (cyclotomicBaseRat_ne_zero hN_pos)),
        ← pow_add, Nat.sub_add_cancel hA2]
    have hden_z : (∏ α ∈ T.zeroArrows, cyclotomicBaseRat (T.mult (.inr α)).natAbs) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun α hα ↦
        cyclotomicBaseRat_ne_zero (Int.natAbs_pos.mpr (h.mult_inr_ne_zero hα))
    have hden_nz : (∏ β ∈ T.nonZeroArrows, cyclotomicBaseRat (T.arrowF β)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun β hβ ↦ cyclotomicBaseRat_ne_zero (T.arrowF_pos hβ)
    have hN_ne := cyclotomicBaseRat_ne_zero hN_pos
    have hω_ne := cyclotomicBaseRat_ne_zero h.one_le_omega
    have habs_eq : T.absAlexQRat = (∏ γ : A, cyclotomicBaseRat N / cyclotomicBaseRat (dFun γ)) /
        (cyclotomicBaseRat N / cyclotomicBaseRat T.omega) ^ 2 := by
      rw [T.absAlexQRat_def, absAlexDoublePrimeRat_eq_of_isWeaklyPositive h, hpRat1, one_pow,
        div_one, hzc_prod, hN_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        hprod_dFun]; field_simp [hN_ne, hω_ne, hden_z, hden_nz]
    rwa [habs_eq]

private theorem absAlexQRat_mem_MPolRatFunc_aux :
    ∀ (n : ℕ) {V A : Type u} [Fintype V] [Fintype A] (T : DecoratedTree V A),
      T.IsWeaklyPositive → Fintype.card V = n → T.absAlexQRat ∈ MPolRatFunc := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V A _ _ T h hcard
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · exfalso; obtain ⟨v₀⟩ := h.nonempty_vert; have := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega
    · exact absAlexQRat_mem_MPolRatFunc_of_card_vert_eq_one T h hcard
    · let _ : Nonempty V := h.nonempty_vert
      have hcard_edges : 0 < T.vertEdges.card := by have := T.card_vertEdges_add_one; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hcard_edges; rw [T.mem_vertEdges] at he
      induction e using Sym2.ind with | _ x y =>
      obtain ⟨v₁, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
      obtain ⟨v₂, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
      have hadj : T.graph.Adj (.inl v₁) (.inl v₂) := he.1
      have h₁ := ih (Fintype.card (T.CutVert (.inl v₁) (.inl v₂)))
        (hcard ▸ T.card_cutVert_lt hadj) (T.enSplitLeft hadj) (h.enSplitLeft hadj) rfl
      have h₂ := ih (Fintype.card (T.CutVert (.inl v₂) (.inl v₁)))
        (hcard ▸ T.card_cutVert_symm_lt hadj) (T.enSplitRight hadj) (h.enSplitRight hadj) rfl
      rw [h.absAlexQRat_enSplitEdge hadj]; exact mul_mem_MPolRatFunc h₁ h₂

/-- For every weakly positive decorated tree `T`, `T.absAlexQRat ∈ MPolRatFunc`. -/
theorem IsWeaklyPositive.absAlexQRat_mem_MPolRatFunc {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.absAlexQRat ∈ MPolRatFunc :=
  absAlexQRat_mem_MPolRatFunc_aux (Fintype.card V) T h rfl

/-- For every weakly positive decorated tree `T`, `T.alexPrimeRat ∈ MPolRatFunc`. -/
theorem IsWeaklyPositive.alexPrimeRat_mem_MPolRatFunc {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.alexPrimeRat ∈ MPolRatFunc := by
  classical
  obtain ⟨α₀, hα₀⟩ := h.nonZeroArrows_nonempty
  have hdvd : T.omega ∣ T.arrowF α₀ := by rw [T.omega_eq_gcd_arrowF]; exact Finset.gcd_dvd hα₀
  have hω_pos := h.one_le_omega
  have hbase := congrArg (algebraMap ℚ[X] (RatFunc ℚ))
    (cyclotomicBase_eq_mul_prod_cyclotomic_of_dvd hω_pos (T.arrowF_pos hα₀) hdvd)
  rw [map_mul, ← cyclotomicBaseRat_def, ← cyclotomicBaseRat_def] at hbase
  have hquo_mem :
      (cyclotomicBaseRat T.omega)⁻¹ * cyclotomicBaseRat (T.arrowF α₀) ∈ MPolRatFunc := by
    rw [mem_MPolRatFunc_iff]
    refine ⟨∏ s ∈ (T.arrowF α₀).divisors \ T.omega.divisors, Polynomial.cyclotomic s ℚ, ?_, ?_⟩
    · exact prod_mem_MPol _ _ fun s hs ↦
        cyclotomic_mem_MPol (Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hs).1)
    · rw [hbase, ← mul_assoc, inv_mul_cancel₀ (cyclotomicBaseRat_ne_zero hω_pos), one_mul]
  have hrest_mem : (∏ α ∈ T.nonZeroArrows.erase α₀, cyclotomicBaseRat (T.arrowF α)) ∈
      MPolRatFunc := prod_mem_MPolRatFunc _ _ fun α hα ↦
    cyclotomicBaseRat_mem_MPolRatFunc (T.arrowF_pos (Finset.mem_erase.mp hα).2)
  rw [T.alexPrimeRat_def, ← cyclotomicBaseRat_eq,
    Finset.prod_congr rfl (fun α _ ↦ (cyclotomicBaseRat_eq (T.arrowF α)).symm),
    ← Finset.mul_prod_erase T.nonZeroArrows (fun α ↦ cyclotomicBaseRat (T.arrowF α)) hα₀,
    ← mul_assoc]
  exact mul_mem_MPolRatFunc hquo_mem hrest_mem

/-- Theorem 5.16: for every positive decorated tree `T`, `T.alexQRat ∈ MPolRatFunc`. -/
theorem IsPositive.alexQRat_mem_MPolRatFunc {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexQRat ∈ MPolRatFunc := h.absAlexQRat_eq ▸ h.isWeaklyPositive.absAlexQRat_mem_MPolRatFunc

/-- Theorem 5.16: for every positive decorated tree `T`, `T.alexDoublePrimeRat ∈ MPolRatFunc`. -/
theorem IsPositive.alexDoublePrimeRat_mem_MPolRatFunc {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexDoublePrimeRat ∈ MPolRatFunc := by
  have heq : T.alexDoublePrimeRat = T.alexQRat * (T.pRat * T.pRat) := by
    rw [← sq, T.alexQRat_def, div_mul_cancel₀ _ (pow_ne_zero 2 h.pRat_ne_zero)]
  rw [heq]; exact mul_mem_MPolRatFunc h.alexQRat_mem_MPolRatFunc
    (mul_mem_MPolRatFunc h.pRat_mem_MPolRatFunc h.pRat_mem_MPolRatFunc)

/-- Theorem 5.16: for every positive decorated tree `T`, `T.alexPrimeRat ∈ MPolRatFunc`. -/
theorem IsPositive.alexPrimeRat_mem_MPolRatFunc {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexPrimeRat ∈ MPolRatFunc := h.isWeaklyPositive.alexPrimeRat_mem_MPolRatFunc

/-- Factorization $\Delta(\mathcal{T}) = \Delta'(\mathcal{T}) \cdot \Delta''(\mathcal{T})$
for positive decorated trees. -/
theorem alexRat_eq_alexPrime_mul_alexDoublePrime (T : DecoratedTree V A) (h : T.IsPositive) :
    T.alexRat = T.alexPrimeRat * T.alexDoublePrimeRat := by
  rw [T.alexDoublePrimeRat_def, mul_div_cancel₀ _ h.alexPrimeRat_ne_zero]

theorem IsPositive.alexRat_eq_alexPrime_mul_alexDoublePrime {T : DecoratedTree V A}
    (h : T.IsPositive) : T.alexRat = T.alexPrimeRat * T.alexDoublePrimeRat :=
  T.alexRat_eq_alexPrime_mul_alexDoublePrime h

/-- Factorization $\Delta(\mathcal{T}) = \Delta'(\mathcal{T}) \cdot \mathscr{Q}(\mathcal{T})
\cdot p(\mathcal{T})^2$ for positive decorated trees. -/
theorem alexRat_eq_alexPrime_mul_alexQ_mul_p_sq (T : DecoratedTree V A) (h : T.IsPositive) :
    T.alexRat = T.alexPrimeRat * T.alexQRat * T.pRat ^ 2 := by
  rw [T.alexQRat_def, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h.pRat_ne_zero),
    T.alexRat_eq_alexPrime_mul_alexDoublePrime h]

theorem IsPositive.alexRat_eq_alexPrime_mul_alexQ_mul_p_sq {T : DecoratedTree V A}
    (h : T.IsPositive) : T.alexRat = T.alexPrimeRat * T.alexQRat * T.pRat ^ 2 :=
  T.alexRat_eq_alexPrime_mul_alexQ_mul_p_sq h

/-- Theorem 5.16: for every positive decorated tree `T`, `T.alexRat ∈ MPolRatFunc`. -/
theorem IsPositive.alexRat_mem_MPolRatFunc {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexRat ∈ MPolRatFunc := by
  rw [T.alexRat_eq_alexPrime_mul_alexDoublePrime h]
  exact mul_mem_MPolRatFunc h.alexPrimeRat_mem_MPolRatFunc h.alexDoublePrimeRat_mem_MPolRatFunc

/-- Degree identity $\deg \Delta(\mathcal{T}) = \omega(\mathcal{T}) - M(\mathcal{T})$
via `RatFunc.intDegree`. -/
theorem alexRat_intDegree (T : DecoratedTree V A) (h : T.IsPositive) :
    T.alexRat.intDegree = (T.omega : ℤ) - T.M := by
  have hfac_ne : ∀ v ∈ T.zeroCells,
      (cyclotomicBaseRat (T.mult v).natAbs) ^ ((T.valency v : ℤ) - 2) ≠ 0 := fun v hv ↦
    zpow_ne_zero _
      (cyclotomicBaseRat_ne_zero (h.isWeaklyPositive.mult_natAbs_pos_of_mem_zeroCells hv))
  rw [← h.absAlexRat_eq, T.absAlexRat_def]; simp_rw [← cyclotomicBaseRat_eq]
  rw [RatFunc.intDegree_mul (cyclotomicBaseRat_ne_zero h.one_le_omega)
      (Finset.prod_ne_zero_iff.mpr hfac_ne),
    intDegree_cyclotomicBaseRat, intDegree_prod_of_ne_zero T.zeroCells _ hfac_ne, T.M_def,
    Finset.sum_congr rfl (g := fun v ↦ T.mult v * ((T.valency v : ℤ) - 2)) fun v hv ↦ ?_,
    sub_neg_eq_add]
  rw [intDegree_zpow_of_ne_zero (cyclotomicBaseRat_ne_zero
    (h.isWeaklyPositive.mult_natAbs_pos_of_mem_zeroCells hv)), intDegree_cyclotomicBaseRat,
    Int.natAbs_of_nonneg (h.mult_pos (T.mem_zeroCells.mp hv)).le, mul_comm]

theorem IsPositive.alexRat_intDegree {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexRat.intDegree = (T.omega : ℤ) - T.M := T.alexRat_intDegree h

/-- Degree identity $\deg \Delta'(\mathcal{T}) = -\omega(\mathcal{T}) + F(\mathcal{T})$
via `RatFunc.intDegree`. -/
theorem alexPrimeRat_intDegree (T : DecoratedTree V A) (h : T.IsPositive) :
    T.alexPrimeRat.intDegree = -(T.omega : ℤ) + T.F := by
  have hfac_ne : ∀ α ∈ T.nonZeroArrows, cyclotomicBaseRat (T.arrowF α) ≠ 0 :=
    fun α hα ↦ cyclotomicBaseRat_ne_zero (T.arrowF_pos hα)
  rw [T.alexPrimeRat_def]; simp_rw [← cyclotomicBaseRat_eq]
  rw [RatFunc.intDegree_mul (inv_ne_zero (cyclotomicBaseRat_ne_zero h.one_le_omega))
      (Finset.prod_ne_zero_iff.mpr hfac_ne),
    RatFunc.intDegree_inv, intDegree_cyclotomicBaseRat,
    intDegree_prod_of_ne_zero T.nonZeroArrows _ hfac_ne, T.F_def]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ intDegree_cyclotomicBaseRat (T.arrowF α)

theorem IsPositive.alexPrimeRat_intDegree {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexPrimeRat.intDegree = -(T.omega : ℤ) + T.F := T.alexPrimeRat_intDegree h

/-- Degree identity $\deg \Delta''(\mathcal{T}) = 2\omega(\mathcal{T}) - M(\mathcal{T}) -
F(\mathcal{T})$ via `RatFunc.intDegree`. -/
theorem alexDoublePrimeRat_intDegree (T : DecoratedTree V A) (h : T.IsPositive) :
    T.alexDoublePrimeRat.intDegree = 2 * (T.omega : ℤ) - T.M - T.F := by
  rw [T.alexDoublePrimeRat_def, RatFunc.intDegree_div h.alexRat_ne_zero h.alexPrimeRat_ne_zero,
    T.alexRat_intDegree h, T.alexPrimeRat_intDegree h]; ring

theorem IsPositive.alexDoublePrimeRat_intDegree {T : DecoratedTree V A} (h : T.IsPositive) :
    T.alexDoublePrimeRat.intDegree = 2 * (T.omega : ℤ) - T.M - T.F :=
  T.alexDoublePrimeRat_intDegree h

private theorem exists_poly_of_mem_MPolRatFunc {r : RatFunc ℚ} {d : ℤ}
    (hm : r ∈ MPolRatFunc) (hd : r.intDegree = d) :
    ∃ f ∈ MPol, r = algebraMap ℚ[X] (RatFunc ℚ) f ∧ (f.natDegree : ℤ) = d := by
  obtain ⟨f, hf, hrf⟩ := mem_MPolRatFunc_iff.mp hm
  exact ⟨f, hf, hrf, (by rw [hrf, RatFunc.intDegree_polynomial] : (f.natDegree : ℤ) = _).trans hd⟩

/-- Polynomial `MPol` witness with exact degree for `T.alexRat`. -/
theorem IsPositive.exists_alexRat_poly {T : DecoratedTree V A} (h : T.IsPositive) :
    ∃ f ∈ MPol, T.alexRat = algebraMap ℚ[X] (RatFunc ℚ) f ∧
      (f.natDegree : ℤ) = (T.omega : ℤ) - T.M :=
  exists_poly_of_mem_MPolRatFunc h.alexRat_mem_MPolRatFunc h.alexRat_intDegree

/-- Polynomial `MPol` witness with exact degree for `T.alexPrimeRat`. -/
theorem IsPositive.exists_alexPrimeRat_poly {T : DecoratedTree V A} (h : T.IsPositive) :
    ∃ f ∈ MPol, T.alexPrimeRat = algebraMap ℚ[X] (RatFunc ℚ) f ∧
      (f.natDegree : ℤ) = -(T.omega : ℤ) + T.F :=
  exists_poly_of_mem_MPolRatFunc h.alexPrimeRat_mem_MPolRatFunc h.alexPrimeRat_intDegree

/-- Polynomial `MPol` witness with exact degree for `T.alexDoublePrimeRat`. -/
theorem IsPositive.exists_alexDoublePrimeRat_poly {T : DecoratedTree V A} (h : T.IsPositive) :
    ∃ f ∈ MPol, T.alexDoublePrimeRat = algebraMap ℚ[X] (RatFunc ℚ) f ∧
      (f.natDegree : ℤ) = 2 * (T.omega : ℤ) - T.M - T.F :=
  exists_poly_of_mem_MPolRatFunc h.alexDoublePrimeRat_mem_MPolRatFunc h.alexDoublePrimeRat_intDegree

/-- Theorem 5.16: for every positive decorated tree `T`, the factorizations
$\Delta(\mathcal{T}) = \Delta'(\mathcal{T}) \Delta''(\mathcal{T}) =
\Delta'(\mathcal{T}) \mathscr{Q}(\mathcal{T}) p(\mathcal{T})^2$ hold, all five rational
functions belong to `MPolRatFunc`, and their degrees (`RatFunc.intDegree` and polynomial
witness `natDegree`) are given by $\omega - M$, $-\omega + F$, and $2\omega - M - F$. -/
theorem theorem_5_16 (T : DecoratedTree V A) (h : T.IsPositive) :
    T.alexRat = T.alexPrimeRat * T.alexDoublePrimeRat ∧
      T.alexRat = T.alexPrimeRat * T.alexQRat * T.pRat ^ 2 ∧
      T.alexRat ∈ MPolRatFunc ∧ T.alexPrimeRat ∈ MPolRatFunc ∧
      T.alexDoublePrimeRat ∈ MPolRatFunc ∧ T.alexQRat ∈ MPolRatFunc ∧
      T.pRat ∈ MPolRatFunc ∧
      T.alexRat.intDegree = (T.omega : ℤ) - T.M ∧
      T.alexPrimeRat.intDegree = -(T.omega : ℤ) + T.F ∧
      T.alexDoublePrimeRat.intDegree = 2 * (T.omega : ℤ) - T.M - T.F ∧
      (∃ f ∈ MPol, T.alexRat = algebraMap ℚ[X] (RatFunc ℚ) f ∧
        (f.natDegree : ℤ) = (T.omega : ℤ) - T.M) ∧
      (∃ f' ∈ MPol, T.alexPrimeRat = algebraMap ℚ[X] (RatFunc ℚ) f' ∧
        (f'.natDegree : ℤ) = -(T.omega : ℤ) + T.F) ∧
      (∃ f'' ∈ MPol, T.alexDoublePrimeRat = algebraMap ℚ[X] (RatFunc ℚ) f'' ∧
        (f''.natDegree : ℤ) = 2 * (T.omega : ℤ) - T.M - T.F) :=
  ⟨T.alexRat_eq_alexPrime_mul_alexDoublePrime h, T.alexRat_eq_alexPrime_mul_alexQ_mul_p_sq h,
    h.alexRat_mem_MPolRatFunc, h.alexPrimeRat_mem_MPolRatFunc,
    h.alexDoublePrimeRat_mem_MPolRatFunc, h.alexQRat_mem_MPolRatFunc, h.pRat_mem_MPolRatFunc,
    T.alexRat_intDegree h, T.alexPrimeRat_intDegree h, T.alexDoublePrimeRat_intDegree h,
    h.exists_alexRat_poly, h.exists_alexPrimeRat_poly, h.exists_alexDoublePrimeRat_poly⟩

end Theorem516

end DecoratedTree

end Papers.arxiv_2409_11559
