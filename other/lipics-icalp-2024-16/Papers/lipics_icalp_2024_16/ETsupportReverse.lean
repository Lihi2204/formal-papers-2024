module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.ETsupport

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse Soundness for Constant-Support Equivalence Testing (`ETsupport`)

This module formalizes Lemmas 50–51 and Proposition 52 of `lipics-icalp-2024-16`:

* Combinatorial and linear-algebraic helpers (`finset_extend_union_gt`,
  `linearIndependent_card_le_vars_card`, `list_nodup_map_prod`, `coeff_evalZeroAt_of_disjoint`,
  `coeff_mul_monomial_add`).
* Lemma 50 (`etSuppPoly_reverse_zx`): any `A ∈ GL` achieving `polySupport (linearSubst A.1 f) ≤ σ`
  maps the `z` and `x` variables to scalar multiples of distinct variables `π w`.
* Lemma 51 (`etSuppPoly_reverse_y`): for each `i`, `L (y_i)` introduces a unique fresh variable
  `ρ i ∉ range π` and its `range π` support lies in `{π (zxRight i)} ∪ oddZSet`.
* Proposition 52 (`etSuppPoly_reverse`): extracting a satisfying assignment `u` for `ψ` from any
  transform `A ∈ GL` achieving support at most `σ`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial

/-! ### Combinatorial and Linear-Algebraic Helpers -/

section ReverseHelpers

/-- Product over a duplicate-free list equals the finset product over `l.toFinset`. -/
theorem list_nodup_map_prod {α M : Type*} [CommMonoid M] [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (f : α → M) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr hnd.1), ih hnd.2]

/-- If `a₀` already contributes at least `2` elements to `f a₀` and the full union has size at
least `r + 1`, then `a₀` extends to an `r`-element subset `T` whose union has size at least
`r + 1`. -/
theorem finset_extend_union_gt {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → Finset β) (r : ℕ) (hr : 1 ≤ r) (hcard : r ≤ Fintype.card α)
    (htot : r + 1 ≤ (Finset.univ.biUnion f).card)
    (a₀ : α) (ha₀ : 2 ≤ (f a₀).card) :
    ∃ T : Finset α, a₀ ∈ T ∧ T.card = r ∧ r + 1 ≤ (T.biUnion f).card := by
  classical
  let U : Finset α := Finset.univ.erase a₀
  have hUcard : U.card = Fintype.card α - 1 := by simp [U]
  by_cases hbig : r + 1 ≤ (f a₀).card
  · obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (s :=
    U) (by omega : r - 1 ≤ U.card)
    have ha0_not : a₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT'sub h)).1 rfl
    refine ⟨insert a₀ T', Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha0_not, hT'card]; omega
    · exact hbig.trans (Finset.card_le_card
        (Finset.subset_biUnion_of_mem f (Finset.mem_insert_self _ _)))
  · have ha0_le : (f a₀).card ≤ r := by omega
    let k := r - (f a₀).card
    have hk_eq : k + (f a₀).card = r := by omega
    let g : α → Finset β := fun j ↦ f j \ f a₀
    have hunion_eq : Finset.univ.biUnion f = f a₀ ∪ U.biUnion g := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, U, g, Finset.mem_erase]
      constructor
      · rintro ⟨j, hyj⟩
        by_cases hy0 : y ∈ f a₀
        · exact Or.inl hy0
        · right
          refine ⟨j, ⟨⟨fun h ↦ hy0 (h ▸ hyj), trivial⟩, hyj, hy0⟩⟩
      · rintro (hy0 | ⟨j, _, hyj, _⟩)
        · exact ⟨a₀, hy0⟩
        · exact ⟨j, hyj⟩
    have hdisj : Disjoint (f a₀) (U.biUnion g) := by
      rw [Finset.disjoint_left]
      intro y hy0 hyU
      obtain ⟨_, _, hys⟩ := Finset.mem_biUnion.mp hyU
      exact (Finset.mem_sdiff.mp hys).2 hy0
    have hUg_card : k + 1 ≤ (U.biUnion g).card := by
      have hc := congrArg Finset.card hunion_eq
      rw [Finset.card_union_of_disjoint hdisj] at hc
      omega
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hUg_card
    have hex : ∀ y ∈ Y, ∃ j ∈ U, y ∈ g j := fun y hy ↦ Finset.mem_biUnion.mp (hYsub hy)
    let pick : {y : β // y ∈ Y} → α := fun y ↦ Classical.choose (hex y.1 y.2)
    have hpick_mem : ∀ y : {y : β // y ∈ Y}, pick y ∈ U ∧ y.1 ∈ g (pick y) :=
      fun y ↦ Classical.choose_spec (hex y.1 y.2)
    let T₀ : Finset α := Finset.univ.image pick
    have hT0_sub : T₀ ⊆ U := by
      intro j hj
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
      exact (hpick_mem y).1
    have hT0_card : T₀.card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp [hYcard])
    have hk_le : k + 1 ≤ r - 1 := by omega
    have hrest_card : r - 1 - T₀.card ≤ (U \ T₀).card := by
      rw [Finset.card_sdiff_of_subset hT0_sub]
      omega
    obtain ⟨T'', hT''sub, hT''card⟩ := Finset.exists_subset_card_eq hrest_card
    have hdisj_T : Disjoint T₀ T'' := Finset.disjoint_left.mpr fun j hj0 hj'' ↦
      (Finset.mem_sdiff.mp (hT''sub hj'')).2 hj0
    have ha0_not0 : a₀ ∉ T₀ := fun h ↦ (Finset.mem_erase.mp (hT0_sub h)).1 rfl
    have ha0_not'' : a₀ ∉ T'' := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hT''sub h)).1).1 rfl
    refine ⟨insert a₀ (T₀ ∪ T''), Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [ha0_not0, ha0_not'']),
        Finset.card_union_of_disjoint hdisj_T, hT''card]
      omega
    · have hsub_bi : f a₀ ∪ Y ⊆ (insert a₀ (T₀ ∪ T'')).biUnion f := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy0 | hyY
        · exact Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_insert_self _ _, hy0⟩
        · let y' : {y : β // y ∈ Y} := ⟨y, hyY⟩
          have hp_mem : pick y' ∈ insert a₀ (T₀ ∪ T'') :=
            Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨y', Finset.mem_univ y', rfl⟩))
          exact Finset.mem_biUnion.mpr ⟨pick y', hp_mem, (Finset.mem_sdiff.mp (hpick_mem y').2).1⟩
      have hdisj_aY : Disjoint (f a₀) Y := Finset.disjoint_left.mpr fun y hy0 hyY ↦ by
        obtain ⟨j, _, hj⟩ := hex y hyY
        exact (Finset.mem_sdiff.mp hj).2 hy0
      calc r + 1 = (f a₀).card + (k + 1) := by omega
        _ = (f a₀ ∪ Y).card := by rw [Finset.card_union_of_disjoint hdisj_aY, hYcard]
        _ ≤ ((insert a₀ (T₀ ∪ T'')).biUnion f).card := Finset.card_le_card hsub_bi

/-- Any `F`-linearly independent family of linear forms `ℓ : ι → MvPolynomial V F` satisfies
`Fintype.card ι ≤ (Finset.univ.biUnion fun i ↦ (ℓ i).vars).card`. -/
theorem linearIndependent_card_le_vars_card {ι V F : Type*} [Fintype ι] [Field F] [DecidableEq V]
    (ℓ : ι → MvPolynomial V F) (hlin : ∀ i, IsLinearForm (ℓ i))
    (hind : LinearIndependent F ℓ) :
    Fintype.card ι ≤ (Finset.univ.biUnion fun i ↦ (ℓ i).vars).card := by
  classical
  let S : Finset V := Finset.univ.biUnion fun i ↦ (ℓ i).vars
  let φ : MvPolynomial V F →ₗ[F] (S → F) :=
    { toFun := fun p s ↦ p.coeff (Finsupp.single s.1 1)
      map_add' := fun p q ↦ by ext s; exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) _
      map_smul' := fun c p ↦ by ext s; exact coeff_smul _ _ _ }
  have hliφ : LinearIndependent F (fun i ↦ φ (ℓ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let P : MvPolynomial V F := ∑ i : ι, g i • ℓ i
    have hP_lin : IsLinearForm P := by
      refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
      simpa [smul_eq_C_mul] using isHomogeneous_C_mul (hlin i) (g i)
    have hP_vars : P.vars ⊆ S := by
      refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun i _ ↦ ?_)
      rw [smul_eq_C_mul]
      refine (vars_mul _ _).trans ?_
      rw [vars_C, Finset.empty_union]
      exact Finset.subset_biUnion_of_mem (fun j ↦ (ℓ j).vars) (Finset.mem_univ i)
    have hP_zero : P = 0 := by
      obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars hP_lin
      rw [hsum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hcoef : P.coeff (Finsupp.single t 1) = 0 := by
        have hφP : φ P = 0 := by
          rw [show P = ∑ i : ι, g i • ℓ i from rfl, map_sum]
          simpa [map_smul] using hg
        exact congrFun hφP ⟨t, hP_vars ht⟩
      rw [hcoef, map_zero, zero_mul]
    exact Fintype.linearIndependent_iff.mp hind g hP_zero
  have hfin := hliφ.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
  exact hfin

/-- Left inclusion `Fin (σ - 5) ↪ Fin ((σ - 5) + n)` identifying `supVarZ` inside `supVarZX`. -/
@[expose] def zxLeft {σ n : ℕ} (t : Fin (σ - 5)) : Fin ((σ - 5) + n) :=
  ⟨t.1, by omega⟩

/-- Right inclusion `Fin n ↪ Fin ((σ - 5) + n)` identifying `supVarX` inside `supVarZX`. -/
@[expose] def zxRight {σ n : ℕ} (i : Fin n) : Fin ((σ - 5) + n) :=
  ⟨(σ - 5) + i.1, by omega⟩

theorem supVarZX_zxLeft {σ n : ℕ} (t : Fin (σ - 5)) :
    supVarZX σ n (zxLeft t) = supVarZ σ n t := Fin.ext rfl

theorem supVarZX_zxRight {σ n : ℕ} (i : Fin n) :
    supVarZX σ n (zxRight i) = supVarX σ n i := Fin.ext rfl

theorem zxLeft_injective {σ n : ℕ} : Function.Injective (zxLeft (σ := σ) (n := n)) := by
  intro a b h; simp only [zxLeft, Fin.ext_iff] at h; exact Fin.ext h

theorem zxRight_injective {σ n : ℕ} : Function.Injective (zxRight (σ := σ) (n := n)) := by
  intro a b h; simp only [zxRight, Fin.ext_iff] at h; exact Fin.ext (by omega)

theorem zxLeft_ne_zxRight {σ n : ℕ} (t : Fin (σ - 5)) (i : Fin n) :
    zxLeft (σ := σ) (n := n) t ≠ zxRight i := by
  simp only [zxLeft, zxRight, Fin.ext_iff, ne_eq]; omega

/-- Substitution sending variables in `S` to `0` and preserving all other variables. -/
@[expose] noncomputable def evalZeroAt {V F : Type*} [CommRing F] [DecidableEq V]
    (S : Finset V) : MvPolynomial V F →ₐ[F] MvPolynomial V F :=
  aeval fun v ↦ if v ∈ S then 0 else X v

/-- `evalZeroAt S` preserves the coefficient of any monomial disjoint from `S`. -/
theorem coeff_evalZeroAt_of_disjoint {V F : Type*} [Field F] [DecidableEq V]
    (S : Finset V) (p : MvPolynomial V F) {m : V →₀ ℕ} (hdisj : Disjoint m.support S) :
    (evalZeroAt (F := F) S p).coeff m = p.coeff m := by
  classical
  have hmon_eval : ∀ (e : V →₀ ℕ) (c : F),
      evalZeroAt (F := F) S (monomial e c) =
        if Disjoint e.support S then monomial e c else 0 := by
    intro e c
    dsimp only [evalZeroAt]
    rw [aeval_monomial]
    split_ifs with hde
    · have hprod : (e.prod fun v k ↦ (if v ∈ S then (0 : MvPolynomial V F) else X v) ^ k) =
          e.prod fun v k ↦ X v ^ k :=
        Finset.prod_congr rfl fun v hv ↦ by
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_left.mp hde hv)]
      rw [hprod, ← aeval_monomial, aeval_X_left, AlgHom.id_apply]
    · obtain ⟨v, hve, hvS⟩ := Finset.not_disjoint_iff.mp hde
      have hne0 : e v ≠ 0 := Finsupp.mem_support_iff.mp hve
      have hterm0 : (if v ∈ S then (0 : MvPolynomial V F) else X v) ^ e v = 0 := by
        simp [hvS, zero_pow hne0]
      change _ * (∏ v ∈ e.support, (if v ∈ S then (0 : MvPolynomial V F) else X v) ^ e v) = 0
      rw [Finset.prod_eq_zero hve hterm0, mul_zero]
  conv_lhs => rw [p.as_sum, map_sum]
  rw [coeff_sum]
  have hterm : ∀ e ∈ p.support,
      (evalZeroAt (F := F) S (monomial e (p.coeff e))).coeff m =
        (monomial e (p.coeff e)).coeff m := fun e _ ↦ by
    rw [hmon_eval]
    split_ifs with hde
    · rfl
    · simp only [coeff_monomial]
      split_ifs with hem
      · exfalso; subst hem; exact hde hdisj
      · rfl
  rw [Finset.sum_congr rfl hterm, ← coeff_sum, ← p.as_sum]

/-- Multiplying by a single monomial shifts coefficients cleanly. -/
theorem coeff_mul_monomial_add {V R : Type*} [CommRing R]
    (g : MvPolynomial V R) (m mz : V →₀ ℕ) (c : R) :
    (g * monomial mz c).coeff (m + mz) = g.coeff m * c := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (m, mz) (Finset.mem_antidiagonal.mpr rfl)]
  · simp [coeff_monomial]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = mz
    · subst hx2
      exact absurd (Prod.ext (add_right_cancel hx) rfl) hne
    · rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx2, mul_zero]

end ReverseHelpers

/-! ### Lemmas 50–51 and Proposition 52 -/

section ReverseMain

/-- Lemma 50: For any `A ∈ GL(supNumVars σ n, F)` with `polySupport (linearSubst A.1 f) ≤ σ`,
every `w : Fin ((σ - 5) + n)` maps under `linearSubst A.1` to a single scaled variable
`C (α w) * X (π w)` for an injection `π`. -/
theorem etSuppPoly_reverse_zx (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Normalized3CNF} (hwf : ψ.WellFormed (σ + 4))
    (A : Matrix.GeneralLinearGroup (Fin (supNumVars σ ψ.numVars)) F)
    (hsupp : polySupport (linearSubst A.1 (etSuppPoly F σ ψ)) ≤ σ) :
    ∃ (π : Fin ((σ - 5) + ψ.numVars) ↪ Fin (supNumVars σ ψ.numVars))
      (α : Fin ((σ - 5) + ψ.numVars) → F),
      ∀ w, α w ≠ 0 ∧ linearSubst A.1 (X (supVarZX σ ψ.numVars w)) = C (α w) * X (π w) := by
  classical
  let n := ψ.numVars
  let L : Fin (supNumVars σ n) → MvPolynomial (Fin (supNumVars σ n)) F :=
    fun v ↦ linearSubst A.1 (X v)
  let ℓ : Fin ((σ - 5) + n) → MvPolynomial (Fin (supNumVars σ n)) F :=
    fun w ↦ L (supVarZX σ n w)
  have hL_ind := linearIndependent_linearSubst_X A
  have hL_lin := isLinearForm_linearSubst_X A
  have hℓ_ind : LinearIndependent F ℓ := hL_ind.comp _ (supVarZX_injective σ n)
  have hℓ_lin : ∀ w, IsLinearForm (ℓ w) := fun w ↦ (hL_lin (supVarZX σ n w)).1
  have hℓ_ne : ∀ w, ℓ w ≠ 0 := fun w ↦ (hL_lin (supVarZX σ n w)).2
  have hn_ge : σ + 4 ≤ n := hwf.1
  have hsup_eq := polySupport_linearSubst_etSuppPoly_eq F hσ hchar (ψ := ψ) A.1
  have hcard_le1 : ∀ w : Fin ((σ - 5) + n), (ℓ w).vars.card ≤ 1 := by
    intro w₀
    by_contra hgt
    have ha0 : 2 ≤ (ℓ w₀).vars.card := by omega
    have htot_ge : σ + 1 ≤ (Finset.univ.biUnion fun w ↦ (ℓ w).vars).card :=
      (by omega : σ + 1 ≤ (σ - 5) + n).trans
        (by simpa using linearIndependent_card_le_vars_card ℓ hℓ_lin hℓ_ind)
    obtain ⟨T, _, hTcard, hTbi⟩ := finset_extend_union_gt (fun w ↦ (ℓ w).vars) σ (by omega)
      (by simpa using (by omega : σ ≤ (σ - 5) + n)) htot_ge w₀ ha0
    let S : Finset ℕ := T.image Fin.val
    have hScard : S.card = σ := by
      rw [Finset.card_image_of_injective T Fin.val_injective, hTcard]
    have hSlt : ∀ x ∈ S, x < (σ - 5) + n := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact w.2
    obtain ⟨l, hl_mem, hl_finset⟩ := exists_mem_kSubsets_of_finset σ S hScard hSlt
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hl_mem
    have hj_lt' : j < (supPList σ ψ.numVars).length := hj_lt
    have hj_eq' : (supPList σ ψ.numVars)[j] = l := hj_eq
    let idx := ψ.clauses.length + j
    have hidx_range : idx ∈ Finset.range
        (ψ.clauses.length + (supPList σ ψ.numVars).length + (supQList σ ψ.numVars).length) :=
      Finset.mem_range.mpr (by change ψ.clauses.length + j < _; omega)
    have hterm_supp : polySupport (linearSubst A.1 (etSuppTerm F σ ψ idx)) ≤ σ := by
      refine le_trans ?_ hsupp
      rw [hsup_eq]
      exact Finset.le_sup (f := fun k ↦ polySupport (linearSubst A.1 (etSuppTerm F σ ψ k)))
        hidx_range
    have hterm_eq : etSuppTerm F σ ψ idx = supPPoly F σ n idx l := by
      rw [etSuppTerm_spec]
      have h1 : ¬ idx < ψ.clauses.length := by omega
      have h2 : idx < ψ.clauses.length + (supPList σ ψ.numVars).length := by omega
      simp only [h1, h2, ↓reduceIte, idx, Nat.add_sub_cancel_left]
      rw [list_getD_eq_getElem _ _ _ hj_lt', hj_eq']
    have hprod_eq :
        ((l.map fun i ↦ if h : i < (σ - 5) + n then X (supVarZX σ n ⟨i, h⟩)
          else (1 : MvPolynomial (Fin (supNumVars σ n)) F)).prod) =
          ∏ w ∈ T, X (supVarZX σ n w) := by
      rw [list_nodup_map_prod l (nodup_of_mem_kSubsets hl_mem), hl_finset]
      change ∏ x ∈ T.image Fin.val, _ = _
      rw [Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      simp [w.2]
    have hsubst_eq : linearSubst A.1 (etSuppTerm F σ ψ idx) =
        (∏ w ∈ T, ℓ w) ^ supExp (ringChar F) σ idx := by
      rw [hterm_eq, supPPoly_spec, map_pow, hprod_eq, map_prod]
    let e : Fin T.card ≃ T := (Finset.equivFin T).symm
    have he_prod : (∏ i : Fin T.card, ℓ (e i)) = ∏ w ∈ T, ℓ w := by
      calc (∏ i : Fin T.card, ℓ (e i))
          = ∏ w : T, ℓ w.1 := Equiv.prod_comp e (fun w : T ↦ ℓ w.1)
        _ = ∏ w ∈ T, ℓ w := Finset.prod_coe_sort T ℓ
    have he_inj : Function.Injective (fun i : Fin T.card ↦ (e i).1) :=
      fun a b h ↦ e.injective (Subtype.ext h)
    have hbi_eq : (Finset.univ.biUnion fun i : Fin T.card ↦ (ℓ (e i).1).vars) =
        T.biUnion fun w ↦ (ℓ w).vars := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hv⟩; exact ⟨(e i).1, (e i).2, hv⟩
      · rintro ⟨w, hwT, hv⟩
        exact ⟨e.symm ⟨w, hwT⟩, by simpa using hv⟩
    have hspec := supExp_spec F hσ hchar idx
    have hclaim26 := polySupport_prod_linearForm_pow_ge
      (fun i : Fin T.card ↦ ℓ (e i).1)
      (fun i ↦ hℓ_lin _)
      (hℓ_ind.comp _ he_inj)
      (by rw [hbi_eq]; exact hTbi)
      hspec.1 hspec.2.2
    rw [he_prod, ← hsubst_eq] at hclaim26
    omega
  have hex : ∀ w : Fin ((σ - 5) + n), ∃ (v : Fin (supNumVars σ n)) (c : F),
      c ≠ 0 ∧ ℓ w = C c * X v :=
    fun w ↦ isLinearForm_eq_C_mul_X_of_card_le_one (hℓ_lin w) (hℓ_ne w) (hcard_le1 w)
  let πFun : Fin ((σ - 5) + n) → Fin (supNumVars σ n) := fun w ↦ Classical.choose (hex w)
  let α : Fin ((σ - 5) + n) → F := fun w ↦ Classical.choose (Classical.choose_spec (hex w))
  have hspec : ∀ w, α w ≠ 0 ∧ ℓ w = C (α w) * X (πFun w) :=
    fun w ↦ Classical.choose_spec (Classical.choose_spec (hex w))
  have hπ_inj : Function.Injective πFun := by
    intro w₁ w₂ heq
    by_contra hne
    have hzero : (α w₂) • ℓ w₁ + (- α w₁) • ℓ w₂ = 0 := by
      rw [(hspec w₁).2, (hspec w₂).2, heq]
      simp only [smul_eq_C_mul, map_neg]
      ring
    have hzero_coeff := Fintype.linearIndependent_iff.mp hℓ_ind
      (fun w ↦ if w = w₁ then α w₂ else if w = w₂ then -α w₁ else 0)
    have hsum_eq : (∑ w, (if w = w₁ then α w₂ else if w = w₂ then -α w₁ else 0) • ℓ w) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ w₂⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase w₁).erase w₂,
          (if w = w₁ then α w₂ else if w = w₂ then -α w₁ else 0) • ℓ w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hw2 : w ≠ w₂ := (Finset.mem_erase.mp hw).1
          have hw1 : w ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [hw1, hw2]
      rw [hrest, add_zero]
      simp only [↓reduceIte, Ne.symm hne]
      exact hzero
    have h1 := hzero_coeff hsum_eq w₁
    simp only [↓reduceIte] at h1
    exact (hspec w₂).1 h1
  exact ⟨⟨πFun, hπ_inj⟩, α, hspec⟩

/-- Lemma 51: Given `π` and `α` from Lemma 50, each `linearSubst A.1 (X (supVarY _ i))` has a
unique fresh variable `ρ i ∉ range π` (with `ρ` injective) and all its `range π` variables lie in
`{π (zxRight i)} ∪ (if Even σ then ∅ else {π (zxLeft ⟨0, hz⟩)})`. -/
theorem etSuppPoly_reverse_y (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Normalized3CNF} (hwf : ψ.WellFormed (σ + 4))
    (A : Matrix.GeneralLinearGroup (Fin (supNumVars σ ψ.numVars)) F)
    (hsupp : polySupport (linearSubst A.1 (etSuppPoly F σ ψ)) ≤ σ)
    (π : Fin ((σ - 5) + ψ.numVars) ↪ Fin (supNumVars σ ψ.numVars))
    (α : Fin ((σ - 5) + ψ.numVars) → F)
    (hπ : ∀ w, α w ≠ 0 ∧ linearSubst A.1 (X (supVarZX σ ψ.numVars w)) = C (α w) * X (π w)) :
    ∃ (ρ : Fin ψ.numVars ↪ Fin (supNumVars σ ψ.numVars)) (β : Fin ψ.numVars → F),
      (∀ i w, ρ i ≠ π w) ∧
      ∀ i : Fin ψ.numVars, β i ≠ 0 ∧
        (linearSubst A.1 (X (supVarY σ ψ.numVars i))).coeff (Finsupp.single (ρ i) 1) = β i ∧
        (linearSubst A.1 (X (supVarY σ ψ.numVars i))).vars ⊆
          {ρ i, π (zxRight i)} ∪
            if Even σ then (∅ : Finset _) else {π (zxLeft ⟨0, by omega⟩)} := by
  classical
  let n := ψ.numVars
  have hn_ge : σ + 4 ≤ n := hwf.1
  let L : Fin (supNumVars σ n) → MvPolynomial (Fin (supNumVars σ n)) F :=
    fun v ↦ linearSubst A.1 (X v)
  have hL_ind := linearIndependent_linearSubst_X A
  have hL_lin := isLinearForm_linearSubst_X A
  let πVars : Finset (Fin (supNumVars σ n)) := Finset.univ.image π
  have hπVars_card : πVars.card = (σ - 5) + n := by
    rw [Finset.card_image_of_injective _ π.injective, Finset.card_fin]
  have hzx_vars : ∀ w : Fin ((σ - 5) + n), (L (supVarZX σ n w)).vars = {π w} := fun w ↦ by
    change (linearSubst A.1 (X (supVarZX σ n w))).vars = {π w}
    rw [(hπ w).2, vars_C_mul _ (hπ w).1, vars_X]
  let nonPi : Fin n → Finset (Fin (supNumVars σ n)) :=
    fun i ↦ (L (supVarY σ n i)).vars \ πVars
  have hT_nonPi : ∀ T : Finset (Fin n), T.card ≤ (T.biUnion nonPi).card := by
    intro T
    let dom := Fin ((σ - 5) + n) ⊕ T
    let idxMap : dom → Fin (supNumVars σ n) :=
      Sum.elim (supVarZX σ n) (fun i ↦ supVarY σ n i.1)
    have hidx_inj : Function.Injective idxMap := by
      rintro (w₁ | i₁) (w₂ | i₂) h
      · exact congrArg Sum.inl (supVarZX_injective _ _ h)
      · exact False.elim (supVarZX_ne_supVarY w₁ i₂.1 h)
      · exact False.elim (supVarZX_ne_supVarY w₂ i₁.1 h.symm)
      · exact congrArg Sum.inr (Subtype.ext (supVarY_injective _ _ h))
    have hvars_sub : (Finset.univ.biUnion fun d : dom ↦ (L (idxMap d)).vars) ⊆
        πVars ∪ T.biUnion nonPi := by
      intro v hv
      obtain ⟨d, _, hvd⟩ := Finset.mem_biUnion.mp hv
      rcases d with w | ⟨i, hiT⟩
      · rw [show idxMap (Sum.inl w) = supVarZX σ n w from rfl, hzx_vars w,
          Finset.mem_singleton] at hvd
        subst hvd
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
      · by_cases hvpi : v ∈ πVars
        · exact Finset.mem_union_left _ hvpi
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, hiT, Finset.mem_sdiff.mpr ⟨hvd, hvpi⟩⟩)
    have hcard := linearIndependent_card_le_vars_card (fun d ↦ L (idxMap d))
      (fun d ↦ (hL_lin (idxMap d)).1) (hL_ind.comp _ hidx_inj)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hcard
    have hle := hcard.trans ((Finset.card_le_card hvars_sub).trans (Finset.card_union_le _ _))
    omega
  have hsup_eq := polySupport_linearSubst_etSuppPoly_eq F hσ hchar (ψ := ψ) A.1
  let oddZSet : Finset (Fin (supNumVars σ n)) :=
    if Even σ then ∅ else {π (zxLeft ⟨0, by omega⟩)}
  let qVars : Finset (Fin n) → Finset (Fin (supNumVars σ n)) := fun T ↦
    oddZSet ∪ (T.image (fun i ↦ π (zxRight i))) ∪ T.biUnion (fun i ↦ (L (supVarY σ n i)).vars)
  have hQ_contra : ∀ (T : Finset (Fin n)), T.card = qPairCount σ →
      σ + 1 ≤ (qVars T).card → False := by
    intro T hTcard htot
    let S : Finset ℕ := T.image Fin.val
    have hScard : S.card = qPairCount σ := by
      rw [Finset.card_image_of_injective T Fin.val_injective, hTcard]
    have hSlt : ∀ x ∈ S, x < n := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.2
    obtain ⟨l, hl_mem, hl_finset⟩ := exists_mem_kSubsets_of_finset (qPairCount σ) S hScard hSlt
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hl_mem
    have hj_lt' : j < (supQList σ ψ.numVars).length := hj_lt
    have hj_eq' : (supQList σ ψ.numVars)[j] = l := hj_eq
    let idx := ψ.clauses.length + (supPList σ ψ.numVars).length + j
    have hidx_range : idx ∈ Finset.range
        (ψ.clauses.length + (supPList σ ψ.numVars).length + (supQList σ ψ.numVars).length) := by
      rw [Finset.mem_range]
      change ψ.clauses.length + (supPList σ ψ.numVars).length + j < _
      omega
    have hterm_supp : polySupport (linearSubst A.1 (etSuppTerm F σ ψ idx)) ≤ σ := by
      refine le_trans ?_ hsupp
      rw [hsup_eq]
      exact Finset.le_sup (f := fun k ↦ polySupport (linearSubst A.1 (etSuppTerm F σ ψ k)))
        hidx_range
    have hterm_eq : etSuppTerm F σ ψ idx = supQPoly F σ n idx l := by
      rw [etSuppTerm_spec]
      have h1 : ¬ idx < ψ.clauses.length := by omega
      have h2 : ¬ idx < ψ.clauses.length + (supPList σ ψ.numVars).length := by omega
      simp only [h1, h2, ↓reduceIte, idx]
      have hsub : ψ.clauses.length + (supPList σ ψ.numVars).length + j -
          (ψ.clauses.length + (supPList σ ψ.numVars).length) = j := by omega
      rw [hsub, list_getD_eq_getElem _ _ _ hj_lt', hj_eq']
    have hpair_prod :
        ((l.map fun i ↦ if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
          else (1 : MvPolynomial (Fin (supNumVars σ n)) F)).prod) =
          (∏ i ∈ T, X (supVarX σ n i)) * (∏ i ∈ T, X (supVarY σ n i)) := by
      rw [list_nodup_map_prod l (nodup_of_mem_kSubsets hl_mem), hl_finset]
      change ∏ x ∈ T.image Fin.val, _ = _
      rw [Finset.prod_image (fun a _ b _ h ↦ Fin.ext h), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [i.2]
    let d := supExp (ringChar F) σ idx
    have hspec := supExp_spec F hσ hchar idx
    by_cases he : Even σ
    · have hsubst : linearSubst A.1 (etSuppTerm F σ ψ idx) =
          ((∏ i ∈ T, L (supVarX σ n i)) * (∏ i ∈ T, L (supVarY σ n i))) ^ d := by
        rw [hterm_eq, supQPoly_spec]
        simp only [he, ↓reduceIte, hpair_prod, map_pow, map_mul, map_prod]
        rfl
      let famDom := T ⊕ T
      let varFn : famDom → Fin (supNumVars σ n) :=
        Sum.elim (fun i ↦ supVarX σ n i.1) (fun i ↦ supVarY σ n i.1)
      have hvar_inj : Function.Injective varFn := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subtype.ext (supVarX_injective _ _ h))
        · exact False.elim (supVarX_ne_supVarY a.1 b.1 h)
        · exact False.elim (supVarX_ne_supVarY b.1 a.1 h.symm)
        · exact congrArg Sum.inr (Subtype.ext (supVarY_injective _ _ h))
      have he_prod : (∏ x : famDom, L (varFn x)) =
          (∏ i ∈ T, L (supVarX σ n i)) * (∏ i ∈ T, L (supVarY σ n i)) := by
        rw [Fintype.prod_sum_type]
        dsimp only [varFn, Sum.elim_inl, Sum.elim_inr]
        rw [Finset.prod_coe_sort T (fun i ↦ L (supVarX σ n i)),
          Finset.prod_coe_sort T (fun i ↦ L (supVarY σ n i))]
      let e : Fin (Fintype.card famDom) ≃ famDom := (Fintype.equivFin famDom).symm
      have hprod_fin : (∏ r : Fin (Fintype.card famDom), L (varFn (e r))) =
          (∏ i ∈ T, L (supVarX σ n i)) * (∏ i ∈ T, L (supVarY σ n i)) := by
        rw [Equiv.prod_comp e (fun x ↦ L (varFn x)), he_prod]
      have hbi_ge : σ + 1 ≤
          (Finset.univ.biUnion fun r : Fin (Fintype.card famDom) ↦
            (L (varFn (e r))).vars).card := by
        have hsub : qVars T ⊆
            Finset.univ.biUnion fun r : Fin (Fintype.card famDom) ↦ (L (varFn (e r))).vars := by
          intro v hv
          simp only [qVars, oddZSet, he, ↓reduceIte, Finset.empty_union] at hv
          rcases Finset.mem_union.mp hv with hv | hv
          · obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hv
            refine Finset.mem_biUnion.mpr ⟨e.symm (Sum.inl ⟨i, hiT⟩), Finset.mem_univ _, ?_⟩
            rw [Equiv.apply_symm_apply]
            change π (zxRight i) ∈ (L (supVarX σ n i)).vars
            rw [← supVarZX_zxRight i, hzx_vars (zxRight i)]
            exact Finset.mem_singleton_self _
          · obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp hv
            refine Finset.mem_biUnion.mpr ⟨e.symm (Sum.inr ⟨i, hiT⟩), Finset.mem_univ _, ?_⟩
            rw [Equiv.apply_symm_apply]
            exact hvi
        exact htot.trans (Finset.card_le_card hsub)
      have hclaim := polySupport_prod_linearForm_pow_ge
        (fun r : Fin (Fintype.card famDom) ↦ L (varFn (e r)))
        (fun r ↦ (hL_lin (varFn (e r))).1)
        (hL_ind.comp _ (hvar_inj.comp e.injective))
        hbi_ge hspec.1 hspec.2.2
      rw [hprod_fin, ← hsubst] at hclaim
      omega
    · have hz : 0 < σ - 5 := by
        have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
        omega
      have hsubst : linearSubst A.1 (etSuppTerm F σ ψ idx) =
          (L (supVarZ σ n ⟨0, hz⟩) *
            ((∏ i ∈ T, L (supVarX σ n i)) * (∏ i ∈ T, L (supVarY σ n i)))) ^ d := by
        rw [hterm_eq, supQPoly_spec]
        simp only [he, hz, ↓reduceIte, ↓reduceDIte, hpair_prod, map_pow, map_mul, map_prod]
        rfl
      let famDom := Unit ⊕ T ⊕ T
      let varFn : famDom → Fin (supNumVars σ n) :=
        Sum.elim (fun _ ↦ supVarZ σ n ⟨0, hz⟩)
          (Sum.elim (fun i ↦ supVarX σ n i.1) (fun i ↦ supVarY σ n i.1))
      have hvar_inj : Function.Injective varFn := by
        rintro (⟨⟩ | a | a) (⟨⟩ | b | b) h
        · rfl
        · exact False.elim (supVarZ_ne_supVarX ⟨0, hz⟩ b.1 h)
        · exact False.elim (supVarZ_ne_supVarY ⟨0, hz⟩ b.1 h)
        · exact False.elim (supVarZ_ne_supVarX ⟨0, hz⟩ a.1 h.symm)
        · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (supVarX_injective _ _ h))
        · exact False.elim (supVarX_ne_supVarY a.1 b.1 h)
        · exact False.elim (supVarZ_ne_supVarY ⟨0, hz⟩ a.1 h.symm)
        · exact False.elim (supVarX_ne_supVarY b.1 a.1 h.symm)
        · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (supVarY_injective _ _ h))
      have he_prod : (∏ x : famDom, L (varFn x)) =
          L (supVarZ σ n ⟨0, hz⟩) *
            ((∏ i ∈ T, L (supVarX σ n i)) * (∏ i ∈ T, L (supVarY σ n i))) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        dsimp only [varFn, Sum.elim_inl, Sum.elim_inr]
        rw [Fintype.prod_unique, Finset.prod_coe_sort T (fun i ↦ L (supVarX σ n i)),
          Finset.prod_coe_sort T (fun i ↦ L (supVarY σ n i))]
      let e : Fin (Fintype.card famDom) ≃ famDom := (Fintype.equivFin famDom).symm
      have hprod_fin : (∏ r : Fin (Fintype.card famDom), L (varFn (e r))) =
          L (supVarZ σ n ⟨0, hz⟩) *
            ((∏ i ∈ T, L (supVarX σ n i)) * (∏ i ∈ T, L (supVarY σ n i))) := by
        rw [Equiv.prod_comp e (fun x ↦ L (varFn x)), he_prod]
      have hbi_ge : σ + 1 ≤
          (Finset.univ.biUnion fun r : Fin (Fintype.card famDom) ↦
            (L (varFn (e r))).vars).card := by
        have hsub : qVars T ⊆
            Finset.univ.biUnion fun r : Fin (Fintype.card famDom) ↦ (L (varFn (e r))).vars := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv | hv
          · rcases Finset.mem_union.mp hv with hv | hv
            · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hv
              subst hv
              refine Finset.mem_biUnion.mpr ⟨e.symm (Sum.inl ()), Finset.mem_univ _, ?_⟩
              rw [Equiv.apply_symm_apply]
              change π (zxLeft ⟨0, hz⟩) ∈ (L (supVarZ σ n ⟨0, hz⟩)).vars
              rw [← supVarZX_zxLeft ⟨0, hz⟩, hzx_vars (zxLeft ⟨0, hz⟩)]
              exact Finset.mem_singleton_self _
            · obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hv
              refine Finset.mem_biUnion.mpr
                ⟨e.symm (Sum.inr (Sum.inl ⟨i, hiT⟩)), Finset.mem_univ _, ?_⟩
              rw [Equiv.apply_symm_apply]
              change π (zxRight i) ∈ (L (supVarX σ n i)).vars
              rw [← supVarZX_zxRight i, hzx_vars (zxRight i)]
              exact Finset.mem_singleton_self _
          · obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp hv
            refine Finset.mem_biUnion.mpr
              ⟨e.symm (Sum.inr (Sum.inr ⟨i, hiT⟩)), Finset.mem_univ _, ?_⟩
            rw [Equiv.apply_symm_apply]
            exact hvi
        exact htot.trans (Finset.card_le_card hsub)
      have hclaim := polySupport_prod_linearForm_pow_ge
        (fun r : Fin (Fintype.card famDom) ↦ L (varFn (e r)))
        (fun r ↦ (hL_lin (varFn (e r))).1)
        (hL_ind.comp _ (hvar_inj.comp e.injective))
        hbi_ge hspec.1 hspec.2.2
      rw [hprod_fin, ← hsubst] at hclaim
      omega
  have hnonPi_eq1 : ∀ i : Fin n, (nonPi i).card = 1 := by
    intro i₀
    have hge1 : 1 ≤ (nonPi i₀).card := by simpa using hT_nonPi {i₀}
    by_contra hne1
    have hge2 : 2 ≤ (nonPi i₀).card := by omega
    have hq_ge : 3 ≤ qPairCount σ := qPairCount_ge_three hσ
    have h2q := two_mul_qPairCount (σ := σ)
    have hq_le_n : qPairCount σ ≤ n := by omega
    have htot_nonPi : qPairCount σ + 1 ≤ (Finset.univ.biUnion nonPi).card := by
      have hu := hT_nonPi Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hu
      omega
    obtain ⟨T, _, hTcard, hTbi⟩ := finset_extend_union_gt nonPi (qPairCount σ)
      (by omega) (by simpa using hq_le_n) htot_nonPi i₀ hge2
    have hdisj1 : Disjoint (oddZSet ∪ T.image (fun i ↦ π (zxRight i))) (T.biUnion nonPi) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv2
      apply (Finset.mem_sdiff.mp hvj).2
      rcases Finset.mem_union.mp hv1 with hvz | hvx
      · by_cases he : Even σ
        · simp [oddZSet, he] at hvz
        · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hvz
          subst hvz
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hvx
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hdisj2 : Disjoint oddZSet (T.image (fun i ↦ π (zxRight i))) := by
      rw [Finset.disjoint_left]
      intro v hvz hvx
      by_cases he : Even σ
      · simp [oddZSet, he] at hvz
      · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hvz
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hvx
        exact zxLeft_ne_zxRight _ j' (π.injective (hvz.symm.trans hj'.symm))
    have hcard_zx : (oddZSet ∪ T.image (fun i ↦ π (zxRight i))).card =
        (if Even σ then 0 else 1) + qPairCount σ := by
      rw [Finset.card_union_of_disjoint hdisj2,
        Finset.card_image_of_injective (f := fun i ↦ π (zxRight i)) T
          (fun _ _ h ↦ zxRight_injective (π.injective h)), hTcard]
      by_cases he : Even σ <;> simp [oddZSet, he]
    have hsub : oddZSet ∪ T.image (fun i ↦ π (zxRight i)) ∪ T.biUnion nonPi ⊆ qVars T := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ hv
      · obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiT,
          (Finset.mem_sdiff.mp hvi).1⟩)
    have hcard_all : σ + 1 ≤ (qVars T).card := by
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_union_of_disjoint hdisj1, hcard_zx]
      omega
    exact hQ_contra T hTcard hcard_all
  have hex_rho : ∀ i : Fin n, ∃ v : Fin (supNumVars σ n), nonPi i = {v} :=
    fun i ↦ Finset.card_eq_one.mp (hnonPi_eq1 i)
  let ρFun : Fin n → Fin (supNumVars σ n) := fun i ↦ Classical.choose (hex_rho i)
  have hρ_eq : ∀ i : Fin n, nonPi i = {ρFun i} := fun i ↦ Classical.choose_spec (hex_rho i)
  have hρ_inj : Function.Injective ρFun := by
    intro i j heq
    by_contra hne
    have h2 := hT_nonPi {i, j}
    rw [Finset.card_pair hne] at h2
    have hbi : ({i, j} : Finset (Fin n)).biUnion nonPi = {ρFun i} := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl | rfl, hvk⟩ <;> rw [hρ_eq, Finset.mem_singleton] at hvk <;> simp [hvk, heq]
      · rintro rfl; exact ⟨i, Or.inl rfl, by rw [hρ_eq]; exact Finset.mem_singleton_self _⟩
    rw [hbi, Finset.card_singleton] at h2
    omega
  have hρ_npi : ∀ i w, ρFun i ≠ π w := by
    intro i w heq
    have hmem : ρFun i ∈ nonPi i := by rw [hρ_eq i]; exact Finset.mem_singleton_self _
    apply (Finset.mem_sdiff.mp hmem).2
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, heq.symm⟩
  let β : Fin n → F := fun i ↦ (L (supVarY σ n i)).coeff (Finsupp.single (ρFun i) 1)
  have hβ_ne : ∀ i : Fin n, β i ≠ 0 := fun i ↦ by
    have hmem : ρFun i ∈ (L (supVarY σ n i)).vars := by
      have hmem' : ρFun i ∈ nonPi i := by rw [hρ_eq i]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp hmem').1
    exact (isLinearForm_eq_sum_vars (hL_lin (supVarY σ n i)).1).2 (ρFun i) hmem
  have hvars_sub : ∀ i₀ : Fin n, (L (supVarY σ n i₀)).vars ⊆
      {ρFun i₀, π (zxRight i₀)} ∪ oddZSet := by
    intro i₀ v hv
    by_cases hvpi : v ∈ πVars
    · by_contra hv_bad
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv_bad
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvpi
      have hw_ne_r : w ≠ zxRight i₀ := fun h ↦ hv_bad.1.2 (congrArg π h)
      have hw_not_oddZ : π w ∉ oddZSet := hv_bad.2
      have hbuildT : ∃ T : Finset (Fin n),
          T.card = qPairCount σ ∧ i₀ ∈ T ∧ π w ∉ T.image (fun i ↦ π (zxRight i)) := by
        by_cases hright : ∃ i₁ : Fin n, w = zxRight i₁
        · obtain ⟨i₁, rfl⟩ := hright
          have hi1_ne : i₁ ≠ i₀ := fun h ↦ hw_ne_r (congrArg zxRight h)
          let U : Finset (Fin n) := (Finset.univ.erase i₁).erase i₀
          have hU_card : qPairCount σ - 1 ≤ U.card := by
            have h2q := two_mul_qPairCount (σ := σ)
            have hc1 : i₁ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
            have hc2 : i₀ ∈ (Finset.univ.erase i₁ : Finset (Fin n)) :=
              Finset.mem_erase.mpr ⟨hi1_ne.symm, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hc2, Finset.card_erase_of_mem hc1, Finset.card_fin]
            omega
          obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hU_card
          have hi0_not : i₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT'sub h)).1 rfl
          have hi1_not : i₁ ∉ T' :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT'sub h)).2).1 rfl
          refine ⟨insert i₀ T', ?_, Finset.mem_insert_self _ _, ?_⟩
          · have hq3 := qPairCount_ge_three hσ
            rw [Finset.card_insert_of_notMem hi0_not, hT'card]; omega
          · intro hm
            obtain ⟨i, hiT, hi_eq⟩ := Finset.mem_image.mp hm
            have hi_eq' : i = i₁ := zxRight_injective (π.injective hi_eq)
            subst hi_eq'
            rcases Finset.mem_insert.mp hiT with h | h
            · exact hi1_ne h
            · exact hi1_not h
        · let U : Finset (Fin n) := Finset.univ.erase i₀
          have hU_card : qPairCount σ - 1 ≤ U.card := by
            have h2q := two_mul_qPairCount (σ := σ)
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
            omega
          obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hU_card
          have hi0_not : i₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT'sub h)).1 rfl
          refine ⟨insert i₀ T', ?_, Finset.mem_insert_self _ _, ?_⟩
          · have hq3 := qPairCount_ge_three hσ
            rw [Finset.card_insert_of_notMem hi0_not, hT'card]; omega
          · intro hm
            obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hm
            exact hright ⟨i, (π.injective hi_eq).symm⟩
      obtain ⟨T, hTcard, hi0T, hpiw_not⟩ := hbuildT
      have hdisj1 : Disjoint (oddZSet ∪ T.image (fun i ↦ π (zxRight i))) (T.image ρFun) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
        rcases Finset.mem_union.mp hx1 with hxz | hxx
        · by_cases he : Even σ
          · simp [oddZSet, he] at hxz
          · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hxz
            exact hρ_npi j _ hxz
        · obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hxx
          exact hρ_npi j _ hj'.symm
      have hdisj2 : Disjoint oddZSet (T.image (fun i ↦ π (zxRight i))) := by
        rw [Finset.disjoint_left]
        intro x hxz hxx
        by_cases he : Even σ
        · simp [oddZSet, he] at hxz
        · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hxz
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hxx
          exact zxLeft_ne_zxRight _ j' (π.injective (hxz.symm.trans hj'.symm))
      have hpiw_not_all : π w ∉ (oddZSet ∪ T.image (fun i ↦ π (zxRight i)) ∪ T.image ρFun) := by
        intro hm
        rcases Finset.mem_union.mp hm with hm | hm
        · rcases Finset.mem_union.mp hm with hm | hm
          · exact hw_not_oddZ hm
          · exact hpiw_not hm
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          exact hρ_npi j w hj
      have hsub_q : insert (π w) (oddZSet ∪ T.image (fun i ↦ π (zxRight i)) ∪ T.image ρFun) ⊆
          qVars T := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₀, hi0T, hv⟩)
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hx
            have hmem : ρFun j ∈ nonPi j := by rw [hρ_eq j]; exact Finset.mem_singleton_self _
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, hjT, (Finset.mem_sdiff.mp hmem).1⟩)
      have hcard_zx : (oddZSet ∪ T.image (fun i ↦ π (zxRight i))).card =
          (if Even σ then 0 else 1) + qPairCount σ := by
        rw [Finset.card_union_of_disjoint hdisj2,
          Finset.card_image_of_injective (f := fun i ↦ π (zxRight i)) T
            (fun _ _ h ↦ zxRight_injective (π.injective h)), hTcard]
        by_cases he : Even σ <;> simp [oddZSet, he]
      have hcard_rho : (T.image ρFun).card = qPairCount σ := by
        rw [Finset.card_image_of_injective _ hρ_inj, hTcard]
      have h2q := two_mul_qPairCount (σ := σ)
      have hcard_all : σ + 1 ≤ (qVars T).card := by
        refine le_trans ?_ (Finset.card_le_card hsub_q)
        rw [Finset.card_insert_of_notMem hpiw_not_all, Finset.card_union_of_disjoint hdisj1,
          hcard_zx, hcard_rho]
        omega
      exact hQ_contra T hTcard hcard_all
    · exact Finset.mem_union_left _ (by
        have hmem : v ∈ nonPi i₀ := Finset.mem_sdiff.mpr ⟨hv, hvpi⟩
        rw [hρ_eq i₀, Finset.mem_singleton] at hmem
        simp [hmem])
  exact ⟨⟨ρFun, hρ_inj⟩, β, hρ_npi, fun i ↦ ⟨hβ_ne i, rfl, hvars_sub i⟩⟩

/-- Proposition 52 (Reverse Soundness): if `polySupport (linearSubst A.1 (etSuppPoly F σ ψ)) ≤ σ`
for some `A ∈ GL(supNumVars σ ψ.numVars, F)`, then `ψ` is satisfiable. -/
theorem etSuppPoly_reverse (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Normalized3CNF} (hwf : ψ.WellFormed (σ + 4))
    (A : Matrix.GeneralLinearGroup (Fin (supNumVars σ ψ.numVars)) F)
    (hsupp : polySupport (linearSubst A.1 (etSuppPoly F σ ψ)) ≤ σ) :
    ψ.Satisfiable := by
  classical
  obtain ⟨π, α, hπ⟩ := etSuppPoly_reverse_zx F hσ hchar hwf A hsupp
  obtain ⟨ρ, β, hρ_npi, hY⟩ := etSuppPoly_reverse_y F hσ hchar hwf A hsupp π α hπ
  let n := ψ.numVars
  have hn_ge : σ + 4 ≤ n := hwf.1
  have hn0 : ψ.numVars ≠ 0 := by omega
  let L : Fin (supNumVars σ n) → MvPolynomial (Fin (supNumVars σ n)) F :=
    fun v ↦ linearSubst A.1 (X v)
  have hL_lin := isLinearForm_linearSubst_X A
  let cCoeff : Fin n → F :=
    fun i ↦ (L (supVarY σ n i)).coeff (Finsupp.single (π (zxRight i)) 1)
  let u : ℕ → Bool :=
    fun j ↦ if h : j < n then decide (cCoeff ⟨j, h⟩ = 0) else false
  refine ⟨u, ?_⟩
  by_contra hu_ne
  rw [Normalized3CNF.eval_spec, List.all_eq_true] at hu_ne
  push Not at hu_ne
  obtain ⟨cl, hcl_mem, hcl_ne⟩ := hu_ne
  have hcl_false : cl.eval u = false := Bool.eq_false_iff.mpr hcl_ne
  obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hcl_mem
  have hc_wf := hwf.2.2.2.1 cl hcl_mem
  let j1 : Fin n := ⟨cl.l1.1, hc_wf.1⟩
  let j2 : Fin n := ⟨cl.l2.1, hc_wf.2.1⟩
  let j3 : Fin n := ⟨cl.l3.1, hc_wf.2.2.1⟩
  have hj12 : j1 ≠ j2 := fun h ↦ hc_wf.2.2.2.1 (Fin.ext_iff.mp h)
  have hj13 : j1 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.1 (Fin.ext_iff.mp h)
  have hj23 : j2 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.2 (Fin.ext_iff.mp h)
  have hsup_eq := polySupport_linearSubst_etSuppPoly_eq F hσ hchar (ψ := ψ) A.1
  have hk_range : k ∈ Finset.range
      (ψ.clauses.length + (supPList σ n).length + (supQList σ n).length) :=
    Finset.mem_range.mpr (by omega)
  have hterm_supp : polySupport (linearSubst A.1 (etSuppTerm F σ ψ k)) ≤ σ := by
    refine le_trans ?_ hsupp
    rw [hsup_eq]
    exact Finset.le_sup (f := fun idx ↦ polySupport (linearSubst A.1 (etSuppTerm F σ ψ idx)))
      hk_range
  have hterm_eq : etSuppTerm F σ ψ k = supClausePoly F σ ψ k cl := by
    rw [etSuppTerm_spec]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, list_getD_eq_getElem _ _ _ hk, hkc]
  let d := supExp (ringChar F) σ k
  have hd_pos : 1 ≤ d := (by omega : 1 ≤ σ + 1).trans (supExp_spec F hσ hchar k).1
  let oddZSet : Finset (Fin (supNumVars σ n)) :=
    if Even σ then ∅ else {π (zxLeft ⟨0, by omega⟩)}
  have hnot_oddZ_rho : ∀ i : Fin n, ρ i ∉ oddZSet := fun i hm ↦ by
    by_cases he : Even σ
    · simp [oddZSet, he] at hm
    · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hm
      exact hρ_npi i _ hm
  have hnot_oddZ_pi : ∀ i : Fin n, π (zxRight i) ∉ oddZSet := fun i hm ↦ by
    by_cases he : Even σ
    · simp [oddZSet, he] at hm
    · simp only [oddZSet, he, ↓reduceIte, Finset.mem_singleton] at hm
      exact zxLeft_ne_zxRight _ i (π.injective hm.symm)
  have heval_lin : ∀ (j : Fin n) (a : F),
      evalZeroAt (F := F) oddZSet (L (supVarY σ n j) - C a * L (supVarX σ n j)) =
        C (β j) * X (ρ j) + C (cCoeff j - a * α (zxRight j)) * X (π (zxRight j)) := by
    intro j a
    obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars (hL_lin (supVarY σ n j)).1
    have hsum' : L (supVarY σ n j) = ∑ i ∈ (L (supVarY σ n j)).vars,
        C ((L (supVarY σ n j)).coeff (Finsupp.single i 1)) * X i := hsum
    have hsub : (L (supVarY σ n j)).vars ⊆ {ρ j, π (zxRight j)} ∪ oddZSet := (hY j).2.2
    have hLy_eq : L (supVarY σ n j) =
        ∑ v ∈ ({ρ j, π (zxRight j)} ∪ oddZSet),
          C ((L (supVarY σ n j)).coeff (Finsupp.single v 1)) * X v := by
      conv_lhs => rw [hsum']
      refine Finset.sum_subset hsub fun v _ hnv ↦ ?_
      have hc0 : (L (supVarY σ n j)).coeff (Finsupp.single v 1) = 0 := by
        by_contra hne
        exact hnv ((mem_vars_iff_mem_support v).mpr ⟨Finsupp.single v 1, mem_support_iff.mpr hne,
          by simp⟩)
      rw [hc0, map_zero, zero_mul]
    have hdisj_odd : Disjoint ({ρ j, π (zxRight j)} : Finset (Fin (supNumVars σ n))) oddZSet := by
      rw [Finset.disjoint_left]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hnot_oddZ_rho j
      · rw [Finset.mem_singleton.mp hv]; exact hnot_oddZ_pi j
    have hLy_eval : evalZeroAt (F := F) oddZSet (L (supVarY σ n j)) =
        C (β j) * X (ρ j) + C (cCoeff j) * X (π (zxRight j)) := by
      rw [hLy_eq, map_sum, Finset.sum_union hdisj_odd]
      have hodd0 : ∑ v ∈ oddZSet,
          evalZeroAt (F := F) oddZSet
            (C ((L (supVarY σ n j)).coeff (Finsupp.single v 1)) * X v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          simp [evalZeroAt, hv]
      rw [hodd0, add_zero, Finset.sum_pair (hρ_npi j (zxRight j))]
      simp only [map_mul, evalZeroAt, algHom_C, algebraMap_eq, aeval_X,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_oddZ_rho j)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_oddZ_pi j))]
      rw [(hY j).2.1]
    have hLx_eval : evalZeroAt (F := F) oddZSet (C a * L (supVarX σ n j)) =
        C (a * α (zxRight j)) * X (π (zxRight j)) := by
      change evalZeroAt (F := F) oddZSet
          (C a * linearSubst A.1 (X (supVarZX σ n (zxRight j)))) = _
      rw [(hπ (zxRight j)).2, map_mul, map_mul, evalZeroAt, algHom_C, algHom_C, algebraMap_eq,
        aeval_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_oddZ_pi j)), map_mul]
      ring
    rw [map_sub, hLy_eval, hLx_eval, map_sub]
    ring
  have htwo_ne : (2 : F) ≠ 0 := by
    rcases hchar with h0 | hgt
    · have : CharP F 0 := ringChar.eq_iff.mp h0
      have : CharZero F := CharP.charP_to_charZero F
      exact two_ne_zero
    · exact (CharP.cast_eq_zero_iff F (ringChar F) 2).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hlit_ne : ∀ (l : ℕ × Bool) (hlt : l.1 < n),
      (u l.1 == l.2) = false →
      cCoeff ⟨l.1, hlt⟩ - (if l.2 then (0 : F) else 1) * α (zxRight ⟨l.1, hlt⟩) ≠ 0 := by
    intro l hlt hf
    cases hp : l.2
    · have hut : u l.1 = true := by
        cases hu' : u l.1
        · exfalso; simp [hp, hu'] at hf
        · rfl
      have hzero : cCoeff ⟨l.1, hlt⟩ = 0 := by
        simpa [u, hlt] using hut
      simp only [Bool.false_eq_true, ↓reduceIte, hzero, one_mul, zero_sub, neg_ne_zero]
      exact (hπ (zxRight ⟨l.1, hlt⟩)).1
    · have huf : u l.1 = false := by
        cases hu' : u l.1
        · rfl
        · exfalso; simp [hp, hu'] at hf
      have hne0 : cCoeff ⟨l.1, hlt⟩ ≠ 0 := by
        simpa [u, hlt] using huf
      simpa [hp] using hne0
  have hcl_lits : (u cl.l1.1 == cl.l1.2) = false ∧ (u cl.l2.1 == cl.l2.2) = false ∧
      (u cl.l3.1 == cl.l3.2) = false := by
    rw [Clause3.eval_spec] at hcl_false
    cases h1 : (u cl.l1.1 == cl.l1.2) <;> cases h2 : (u cl.l2.1 == cl.l2.2) <;>
      cases h3 : (u cl.l3.1 == cl.l3.2) <;> simp_all
  let a1 : F := if cl.l1.2 then 0 else 1
  let a2 : F := if cl.l2.2 then 0 else 1
  let a3 : F := if cl.l3.2 then 0 else 1
  let q1 := evalZeroAt (F := F) oddZSet (L (supVarY σ n j1) - C a1 * L (supVarX σ n j1)) ^ 2
  let q2 := evalZeroAt (F := F) oddZSet (L (supVarY σ n j2) - C a2 * L (supVarX σ n j2)) ^ 2
  let q3 := evalZeroAt (F := F) oddZSet (L (supVarY σ n j3) - C a3 * L (supVarX σ n j3)) ^ 2
  let m1 : Fin (supNumVars σ n) →₀ ℕ :=
    Finsupp.single (ρ j1) 1 + Finsupp.single (π (zxRight j1)) 1
  let m2 : Fin (supNumVars σ n) →₀ ℕ :=
    Finsupp.single (ρ j2) 1 + Finsupp.single (π (zxRight j2)) 1
  let m3 : Fin (supNumVars σ n) →₀ ℕ :=
    Finsupp.single (ρ j3) 1 + Finsupp.single (π (zxRight j3)) 1
  have hsq_prop : ∀ (j : Fin n) (a : F),
      cCoeff j - a * α (zxRight j) ≠ 0 →
      (evalZeroAt (F := F) oddZSet (L (supVarY σ n j) - C a * L (supVarX σ n j)) ^ 2).vars ⊆
          {ρ j, π (zxRight j)} ∧
      (evalZeroAt (F := F) oddZSet (L (supVarY σ n j) - C a * L (supVarX σ n j)) ^ 2).coeff
          (Finsupp.single (ρ j) 1 + Finsupp.single (π (zxRight j)) 1) =
        2 * β j * (cCoeff j - a * α (zxRight j)) := by
    intro j a _hda
    rw [heval_lin j a]
    let yj := ρ j
    let xj := π (zxRight j)
    let b := β j
    let d_c := cCoeff j - a * α (zxRight j)
    have hyx : yj ≠ xj := hρ_npi j (zxRight j)
    refine ⟨(vars_pow _ _).trans ((vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)), ?_⟩
    · exact (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; simp)
        (vars_X.subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
    · exact (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; simp)
        (vars_X.subset.trans (by simp [Finset.subset_iff])))
    · have hXm : ∀ (c : F) (v : Fin (supNumVars σ n)),
          C c * (X v : MvPolynomial _ F) = monomial (Finsupp.single v 1) c := fun c v ↦ by
        rw [C_mul_X_eq_monomial]
      have hexp : (C b * X yj + C d_c * X xj : MvPolynomial _ F) ^ 2 =
          monomial (Finsupp.single yj 2) (b ^ 2) +
          monomial (Finsupp.single yj 1 + Finsupp.single xj 1) (2 * b * d_c) +
          monomial (Finsupp.single xj 2) (d_c ^ 2) := by
        rw [add_sq, hXm b yj, hXm d_c xj, monomial_pow, monomial_pow]
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hcross : 2 * monomial (Finsupp.single yj 1) b * monomial (Finsupp.single xj 1) d_c =
            monomial (Finsupp.single yj 1 + Finsupp.single xj 1) (2 * b * d_c) := by
          rw [mul_assoc, monomial_mul_monomial, two_mul, ← map_add]
          congr 1
          ring
        rw [hcross]
      have hcoeff_add : ∀ (p q : MvPolynomial (Fin (supNumVars σ n)) F) (m),
          (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦
        DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
      rw [hexp, hcoeff_add, hcoeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
      have h1 : Finsupp.single yj 2 ≠ Finsupp.single yj 1 + Finsupp.single xj 1 := by
        intro h; have := Finsupp.ext_iff.mp h yj; simp [hyx] at this
      have h2 : Finsupp.single xj 2 ≠ Finsupp.single yj 1 + Finsupp.single xj 1 := by
        intro h; have := Finsupp.ext_iff.mp h xj; simp [hyx.symm] at this
      dsimp only [yj, xj, b, d_c] at h1 h2 ⊢
      simp [h1, h2]
  have hd1_ne : cCoeff j1 - a1 * α (zxRight j1) ≠ 0 := hlit_ne cl.l1 hc_wf.1 hcl_lits.1
  have hd2_ne : cCoeff j2 - a2 * α (zxRight j2) ≠ 0 := hlit_ne cl.l2 hc_wf.2.1 hcl_lits.2.1
  have hd3_ne : cCoeff j3 - a3 * α (zxRight j3) ≠ 0 := hlit_ne cl.l3 hc_wf.2.2.1 hcl_lits.2.2
  obtain ⟨hq1_vars, hq1_c⟩ := hsq_prop j1 a1 hd1_ne
  obtain ⟨hq2_vars, hq2_c⟩ := hsq_prop j2 a2 hd2_ne
  obtain ⟨hq3_vars, hq3_c⟩ := hsq_prop j3 a3 hd3_ne
  have hcq1_ne : q1.coeff m1 ≠ 0 := by
    rw [hq1_c]; exact mul_ne_zero (mul_ne_zero htwo_ne (hY j1).1) hd1_ne
  have hcq2_ne : q2.coeff m2 ≠ 0 := by
    rw [hq2_c]; exact mul_ne_zero (mul_ne_zero htwo_ne (hY j2).1) hd2_ne
  have hcq3_ne : q3.coeff m3 ≠ 0 := by
    rw [hq3_c]; exact mul_ne_zero (mul_ne_zero htwo_ne (hY j3).1) hd3_ne
  have hm1_sub : m1.support ⊆ q1.vars := fun v hv ↦
    (mem_vars_iff_mem_support v).mpr ⟨m1, mem_support_iff.mpr hcq1_ne, hv⟩
  have hm2_sub : m2.support ⊆ q2.vars := fun v hv ↦
    (mem_vars_iff_mem_support v).mpr ⟨m2, mem_support_iff.mpr hcq2_ne, hv⟩
  have hm3_sub : m3.support ⊆ q3.vars := fun v hv ↦
    (mem_vars_iff_mem_support v).mpr ⟨m3, mem_support_iff.mpr hcq3_ne, hv⟩
  have hpair_disj : ∀ a b : Fin n, a ≠ b →
      Disjoint ({ρ a, π (zxRight a)} : Finset _) {ρ b, π (zxRight b)} := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    rcases Finset.mem_insert.mp hva with rfl | hva <;>
      rcases Finset.mem_insert.mp hvb with h | h
    · exact hab (ρ.injective h)
    · exact hρ_npi a (zxRight b) (Finset.mem_singleton.mp h)
    · rw [Finset.mem_singleton.mp hva] at h; exact (hρ_npi b (zxRight a) h.symm)
    · exact hab (zxRight_injective (π.injective
        ((Finset.mem_singleton.mp hva).symm.trans (Finset.mem_singleton.mp h))))
  have hdisj12 : Disjoint q1.vars q2.vars :=
    (hpair_disj j1 j2 hj12).mono hq1_vars hq2_vars
  have hdisj12_3 : Disjoint (q1 * q2).vars q3.vars := by
    refine Finset.disjoint_of_subset_left (vars_mul q1 q2) (Finset.disjoint_union_left.mpr ⟨?_, ?_⟩)
    · exact (hpair_disj j1 j3 hj13).mono hq1_vars hq3_vars
    · exact (hpair_disj j2 j3 hj23).mono hq2_vars hq3_vars
  have hcq12 : (q1 * q2).coeff (m1 + m2) = q1.coeff m1 * q2.coeff m2 :=
    coeff_mul_of_disjoint_vars q1 q2 m1 m2 hdisj12 hm1_sub hm2_sub
  have hm12_sub : (m1 + m2).support ⊆ (q1 * q2).vars := fun v hv ↦
    (mem_vars_iff_mem_support v).mpr
      ⟨m1 + m2, mem_support_iff.mpr (by rw [hcq12]; exact mul_ne_zero hcq1_ne hcq2_ne), hv⟩
  have hcq123 : (q1 * q2 * q3).coeff (m1 + m2 + m3) = q1.coeff m1 * q2.coeff m2 * q3.coeff m3 := by
    rw [coeff_mul_of_disjoint_vars (q1 * q2) q3 (m1 + m2) m3 hdisj12_3 hm12_sub hm3_sub, hcq12]
  have hcq123_ne : (q1 * q2 * q3).coeff (m1 + m2 + m3) ≠ 0 := by
    rw [hcq123]; exact mul_ne_zero (mul_ne_zero hcq1_ne hcq2_ne) hcq3_ne
  let pBase : MvPolynomial (Fin (supNumVars σ n)) F :=
    (L (supVarY σ n j1) - C a1 * L (supVarX σ n j1)) ^ 2 *
    (L (supVarY σ n j2) - C a2 * L (supVarX σ n j2)) ^ 2 *
    (L (supVarY σ n j3) - C a3 * L (supVarX σ n j3)) ^ 2
  have hdisj_m123 : Disjoint (m1 + m2 + m3).support oddZSet := by
    rw [Finset.disjoint_left]
    intro v hv hm
    have hv_mem : v ∈ ({ρ j1, π (zxRight j1)} : Finset _) ∪
        {ρ j2, π (zxRight j2)} ∪ {ρ j3, π (zxRight j3)} := by
      have hv' : v ∈ m1.support ∨ v ∈ m2.support ∨ v ∈ m3.support := by
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hv ⊢
        omega
      simp only [Finset.mem_union]
      rcases hv' with h | h | h
      · exact Or.inl (Or.inl (hq1_vars (hm1_sub h)))
      · exact Or.inl (Or.inr (hq2_vars (hm2_sub h)))
      · exact Or.inr (hq3_vars (hm3_sub h))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
      first | exact hnot_oddZ_rho _ hm | exact hnot_oddZ_pi _ hm
  have hpBase_ne : pBase.coeff (m1 + m2 + m3) ≠ 0 := by
    rw [← coeff_evalZeroAt_of_disjoint (F := F) oddZSet pBase hdisj_m123]
    have hq_eq : evalZeroAt (F := F) oddZSet pBase = q1 * q2 * q3 := by
      simp only [pBase, q1, q2, q3, map_mul, map_pow]
    rw [hq_eq]
    exact hcq123_ne
  let mz : Fin (supNumVars σ n) →₀ ℕ :=
    ∑ t : Fin (σ - 5), Finsupp.single (π (zxLeft t)) d
  let coeffZ : F := ∏ t : Fin (σ - 5), (α (zxLeft t)) ^ d
  have hcoeffZ_ne : coeffZ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦
    pow_ne_zero _ (hπ (zxLeft t)).1
  have hprod_z : (∏ t : Fin (σ - 5), L (supVarZ σ n t)) ^ d = monomial mz coeffZ := by
    rw [← Finset.prod_pow]
    have hterm_z : ∀ t : Fin (σ - 5), L (supVarZ σ n t) ^ d =
        monomial (Finsupp.single (π (zxLeft t)) d) (α (zxLeft t) ^ d) := fun t ↦ by
      change (linearSubst A.1 (X (supVarZX σ n (zxLeft t)))) ^ d = _
      rw [(hπ (zxLeft t)).2, mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one]
    simp_rw [hterm_z]
    have hgen : ∀ S : Finset (Fin (σ - 5)),
        ∏ t ∈ S, monomial (Finsupp.single (π (zxLeft t)) d) (α (zxLeft t) ^ d) =
          monomial (∑ t ∈ S, Finsupp.single (π (zxLeft t)) d) (∏ t ∈ S, α (zxLeft t) ^ d) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
          monomial_mul_monomial]
    exact hgen Finset.univ
  have hsubst_cl : linearSubst A.1 (etSuppTerm F σ ψ k) = pBase * monomial mz coeffZ := by
    rw [hterm_eq, supClausePoly_spec]
    simp only [hn0, ↓reduceDIte]
    have hj1' : (⟨min cl.l1.1 (ψ.numVars - 1), by omega⟩ : Fin n) = j1 :=
      Fin.ext (Nat.min_eq_left (by omega))
    have hj2' : (⟨min cl.l2.1 (ψ.numVars - 1), by omega⟩ : Fin n) = j2 :=
      Fin.ext (Nat.min_eq_left (by omega))
    have hj3' : (⟨min cl.l3.1 (ψ.numVars - 1), by omega⟩ : Fin n) = j3 :=
      Fin.ext (Nat.min_eq_left (by omega))
    rw [hj1', hj2', hj3']
    have hl_eq :
        ((X (supVarY σ n j1) - C a1 * X (supVarX σ n j1)) *
         (X (supVarY σ n j2) - C a2 * X (supVarX σ n j2)) *
         (X (supVarY σ n j3) - C a3 * X (supVarX σ n j3))) ^ 2 *
          (∏ t : Fin (σ - 5), X (supVarZ σ n t)) ^ d =
          ((X (supVarY σ n j1) - C a1 * X (supVarX σ n j1)) ^ 2 *
           (X (supVarY σ n j2) - C a2 * X (supVarX σ n j2)) ^ 2 *
           (X (supVarY σ n j3) - C a3 * X (supVarX σ n j3)) ^ 2) *
          (∏ t : Fin (σ - 5), X (supVarZ σ n t)) ^ d := by ring
    change linearSubst A.1
      (((X (supVarY σ n j1) - C a1 * X (supVarX σ n j1)) *
        (X (supVarY σ n j2) - C a2 * X (supVarX σ n j2)) *
        (X (supVarY σ n j3) - C a3 * X (supVarX σ n j3))) ^ 2 *
          (∏ t : Fin (σ - 5), X (supVarZ σ n t)) ^ d) = _
    rw [hl_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_prod]
    simp only [map_sub, map_mul, show ∀ c : F, linearSubst A.1 (C c) = C c from fun _ ↦
      by simp [linearSubst]]
    rw [← hprod_z]
  have hm_mem : m1 + m2 + m3 + mz ∈ (linearSubst A.1 (etSuppTerm F σ ψ k)).support := by
    rw [hsubst_cl, mem_support_iff, coeff_mul_monomial_add]
    exact mul_ne_zero hpBase_ne hcoeffZ_ne
  let mAll := m1 + m2 + m3 + mz
  have hsupp_all : mAll.support.card = σ + 1 := by
    let zS : Finset (Fin (supNumVars σ n)) := Finset.univ.image (fun t ↦ π (zxLeft t))
    let sixS : Finset (Fin (supNumVars σ n)) :=
      {ρ j1, π (zxRight j1), ρ j2, π (zxRight j2), ρ j3, π (zxRight j3)}
    have hsup_eq_m : mAll.support = zS ∪ sixS := by
      ext v
      rw [Finsupp.mem_support_iff]
      have hsum_z : mz v = ∑ t : Fin (σ - 5), Finsupp.single (π (zxLeft t)) d v :=
        map_sum (Finsupp.applyAddHom v) _ _
      simp only [mAll, Finsupp.add_apply, hsum_z, m1, m2, m3]
      simp only [zS, sixS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        by_cases hz : ∃ t, π (zxLeft t) = v
        · exact Or.inl hz
        · right
          have hz0 : ∑ t : Fin (σ - 5), Finsupp.single (π (zxLeft t)) d v = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [Finsupp.single_apply, ite_eq_right_iff]
              intro he; exact absurd ⟨t, he⟩ hz
          rw [hz0, add_zero] at hne
          simp only [Finsupp.single_apply] at hne
          by_cases h1 : ρ j1 = v
          · exact Or.inl h1.symm
          · by_cases h2 : π (zxRight j1) = v
            · exact Or.inr (Or.inl h2.symm)
            · by_cases h3 : ρ j2 = v
              · exact Or.inr (Or.inr (Or.inl h3.symm))
              · by_cases h4 : π (zxRight j2) = v
                · exact Or.inr (Or.inr (Or.inr (Or.inl h4.symm)))
                · by_cases h5 : ρ j3 = v
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5.symm))))
                  · by_cases h6 : π (zxRight j3) = v
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6.symm))))
                    · exfalso
                      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, add_zero] at hne
                      exact absurd rfl hne
      · rintro (⟨t, rfl⟩ | heq)
        · have hsingle : (1 : ℕ) ≤
              ∑ s : Fin (σ - 5), Finsupp.single (π (zxLeft s)) d (π (zxLeft t)) :=
            le_trans hd_pos (Finset.single_le_sum (f := fun s : Fin (σ - 5) ↦
                Finsupp.single (π (zxLeft s)) d (π (zxLeft t)))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t) |>.trans_eq' (by simp))
          omega
        · rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Finsupp.single_apply]
    have hdisj_z6 : Disjoint zS sixS := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv1
      simp only [sixS, Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with h | h | h | h | h | h
      · exact hρ_npi j1 _ h.symm
      · exact zxLeft_ne_zxRight t j1 (π.injective h)
      · exact hρ_npi j2 _ h.symm
      · exact zxLeft_ne_zxRight t j2 (π.injective h)
      · exact hρ_npi j3 _ h.symm
      · exact zxLeft_ne_zxRight t j3 (π.injective h)
    have hzS_card : zS.card = σ - 5 := by
      dsimp only [zS]
      rw [Finset.card_image_of_injective Finset.univ
        (fun _ _ h ↦ zxLeft_injective (π.injective h)),
        Finset.card_fin]
    have hsix_card : sixS.card = 6 := by
      have hrr : ∀ {a b : Fin n}, a ≠ b → ρ a ≠ ρ b := fun h h' ↦ h (ρ.injective h')
      have hxx : ∀ {a b : Fin n}, a ≠ b → π (zxRight a) ≠ π (zxRight b) :=
        fun h h' ↦ h (zxRight_injective (π.injective h'))
      rw [Finset.card_insert_of_notMem (by simp [hρ_npi j1, hrr hj12, hrr hj13]),
        Finset.card_insert_of_notMem (by simp [(hρ_npi j2 _).symm, hxx hj12, (hρ_npi j3 _).symm,
          hxx hj13]),
        Finset.card_insert_of_notMem (by simp [hρ_npi j2, hrr hj23]),
        Finset.card_insert_of_notMem (by simp [(hρ_npi j3 _).symm, hxx hj23]),
        Finset.card_insert_of_notMem (by simp [hρ_npi j3]), Finset.card_singleton]
    rw [hsup_eq_m, Finset.card_union_of_disjoint hdisj_z6, hzS_card, hsix_card]
    omega
  have hle_sup : σ + 1 ≤ polySupport ((linearSubst A.1) (etSuppTerm F σ ψ k)) :=
    hsupp_all ▸ Finset.le_sup (f := fun m : Fin (supNumVars σ n) →₀ ℕ ↦
      m.support.card) hm_mem
  exact absurd (hle_sup.trans hterm_supp) (Nat.not_succ_le_self σ)

end ReverseMain

end Papers.lipics_icalp_2024_16
