module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.ETSparseCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# NP-hardness of non-homogeneous $\mathrm{ETsparse}$ (Theorem 1(1))

This module completes the non-homogeneous reduction of Baraskar–Dewan–Saha–Sinha
(`ETSparse_NPhard.tex` §3.1–3.3, §3.5.1–3.5.2 and `Appendix.tex` §A.1) using the algebraic core in
`ETSparseCore`:

- Reverse-direction satisfiability extraction (`etAff_bwd_satisfiable`).
- Constructive canonical sparse representation (`etAffSparsePoly`, `toMvPolynomial_etAffSparsePoly`,
  `isCanonicalSparseRep_etAffSparsePoly`, `etAffPoly_sparsity_bounds`).
- Polynomial-time parameter selection (`roundToGoodDeg`, `etAffReduction`) and **Theorem 1(1)**
  (`theorem_etSparse_npHard_nonHomog`, `theorem_etSparse_npHard_nonHomog_direct`) over every field,
  plus an unconditional non-degenerate witness (`witness_etSparse_nonHomog`).
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

section ReverseDirection

variable {F : Type*} [Field F]

/-- **Reverse direction (Lemmas A.1–A.4 + Propositions 3.2 & 3.6)**: if `affineSubst A b f` has
sparsity `≤ s₀`, then `ψ` is satisfiable. -/
theorem etAff_bwd_satisfiable {isChar2 : Bool} {d₁ d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1)
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd1 : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁)
    (hd2 : 2 * d₃ ≤ d₂)
    (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    (hd4 : ψ.clauses.length ≤ d₄)
    (hg1 : GoodBinomDeg F d₁) (hg2 : GoodBinomDeg F d₂)
    (hg3 : GoodBinomDeg F d₃) (hg4 : GoodBinomDeg F d₄)
    {A : Matrix (Fin (2 * ψ.numVars + 1)) (Fin (2 * ψ.numVars + 1)) F} (hA : IsUnit A.det)
    {b : Fin (2 * ψ.numVars + 1) → F}
    (hle : polySparsity (affineSubst A b (etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ.2.2.1)) ≤
      etTargetS ψ.numVars ψ.clauses.length d₃ d₄) :
    ψ.Satisfiable := by
  classical
  have hn : 1 ≤ ψ.numVars := hψ.1
  -- Step 1: `b_{x₀} = 0` and `A(x₀) = C c₀ * X v₀`.
  have hx0_triv : ¬ (b (etIdxX0 ψ.numVars) ≠ 0 ∨
      2 ≤ polySparsity (linearSubst A (X (etIdxX0 ψ.numVars)))) := by
    intro hnt
    have hbig :=
      etAff_x0_fixed_or_large_sparsity (isChar2 := isChar2) hψ.2.2.1 hn hd1 hd2 hd3 hg1 hA b hnt
    have : etTargetS ψ.numVars ψ.clauses.length d₃ d₄ < d₁ - (3 * ψ.numVars * (d₂ + 1) + d₃) := by
      rw [etTargetS_eq]
      have hnd : ψ.numVars * (d₃ + 3) ≤ 3 * ψ.numVars * (d₂ + 1) := by
        calc ψ.numVars * (d₃ + 3) ≤ ψ.numVars * (3 * (d₂ + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * ψ.numVars * (d₂ + 1) := by ring
      have h6 : 6 * ψ.numVars * (d₂ + 1) =
          3 * ψ.numVars * (d₂ + 1) + 3 * ψ.numVars * (d₂ + 1) := by ring
      omega
    omega
  push Not at hx0_triv
  obtain ⟨hbx0, hℓx0_le1⟩ := hx0_triv
  have hℓx0_lin : IsLinearForm (linearSubst A (X (etIdxX0 ψ.numVars))) :=
    isLinearForm_linearSubst_X A _
  have hℓx0_ne : linearSubst A (X (etIdxX0 ψ.numVars)) ≠ 0 :=
    (linearIndependent_linearSubst_X hA).ne_zero (etIdxX0 ψ.numVars)
  have hℓx0_sp1 : polySparsity (linearSubst A (X (etIdxX0 ψ.numVars))) = 1 := by
    have : 1 ≤ polySparsity (linearSubst A (X (etIdxX0 ψ.numVars))) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓx0_ne)
    omega
  obtain ⟨v₀, c₀, hc₀, hℓx0_eq⟩ := hℓx0_lin.eq_C_mul_X_of_polySparsity_eq_one hℓx0_sp1
  have hx0_aff : affineSubst A b (X (etIdxX0 ψ.numVars)) = C c₀ * X v₀ := by
    rw [affineSubst_X, hbx0, map_zero, add_zero, ← linearSubst_X_eq, hℓx0_eq]
  -- Step 2: Variable-degree separation splits `polySparsity (f(Az+b))`.
  have hsum := etAff_sparsity_sum_of_x0_fixed (isChar2 :=
    isChar2) hψ.2.2.1 hn hd1 hd2 hd3 hc₀ hx0_aff
  rw [hsum] at hle
  -- Step 3: For every `i`, `S(Q_i(Az+b)) < 2 d₃ + 3`, extracting `(v i, w i, α i, β i, u i)`.
  have hqi_all := fun i : Fin ψ.numVars =>
    etAff_qi_sparsity_analysis (isChar2 := isChar2) hchar hd2 hg2 hg3 hA hc₀ hx0_aff i
  have hqi_lt : ∀ i : Fin ψ.numVars,
      polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
      polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
      polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)) < 2 * d₃ + 3 := by
    intro j
    by_contra hge
    push Not at hge
    have hsumQ_ge : ψ.numVars * (d₃ + 3) + d₃ ≤
        ∑ i : Fin ψ.numVars,
          (polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
           polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
           polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i))) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin ψ.numVars =>
          polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
          polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
          polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)))
        (Finset.mem_univ j)
      have hrest : (ψ.numVars - 1) * (d₃ + 3) ≤
          ∑ i ∈ Finset.univ.erase j,
            (polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
             polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
             polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i))) := by
        calc (ψ.numVars - 1) * (d₃ + 3)
            = ∑ _i ∈ Finset.univ.erase j, (d₃ + 3) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun i _ => (hqi_all i).1
      have hmul : (ψ.numVars - 1) * (d₃ + 3) + (2 * d₃ + 3) = ψ.numVars * (d₃ + 3) + d₃ := by
        cases hnv : ψ.numVars with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; ring
      omega
    rw [etTargetS_eq] at hle
    omega
  -- Extract witness functions `v, w, α, β, u` via `Classical.choose`.
  have hex : ∀ i : Fin ψ.numVars,
      ∃ t : (Fin (2 * ψ.numVars + 1) × Fin (2 * ψ.numVars + 1)) × (F × F) × Bool,
      b (etIdxX ψ.numVars i) = 0 ∧ b (etIdxY ψ.numVars i) = 0 ∧
      t.2.1.1 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧
      linearSubst A (X (etIdxX ψ.numVars i)) = C t.2.1.1 * X t.1.1 ∧
      linearSubst A (X (etIdxY ψ.numVars i)) =
        C t.2.1.2 * X t.1.2 +
          C (if isChar2 then (if t.2.2 then (0 : F) else 1) else (if t.2.2 then -1 else 1)) *
            (C t.2.1.1 * X t.1.1) := by
    intro i
    obtain ⟨hbx, hby, v, w, α, β, ui, hα, hβ, hx, hy⟩ := (hqi_all i).2 (hqi_lt i)
    exact ⟨((v, w), (α, β), ui), hbx, hby, hα, hβ, hx, hy⟩
  choose t ht using hex
  let v : Fin ψ.numVars → Fin (2 * ψ.numVars + 1) := fun i => (t i).1.1
  let w : Fin ψ.numVars → Fin (2 * ψ.numVars + 1) := fun i => (t i).1.2
  let α : Fin ψ.numVars → F := fun i => (t i).2.1.1
  let β : Fin ψ.numVars → F := fun i => (t i).2.1.2
  let u : Fin ψ.numVars → Bool := fun i => (t i).2.2
  -- Pairwise distinctness of `v₀, v i, w i`.
  have hdist := pairwise_distinct_of_linearSubst_triangular hA (v₀ := v₀) (v := v) (w := w)
    (by rw [hℓx0_eq, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.2.2.1, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.2.2.2, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w]))) ?_
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v]))))
  obtain ⟨_, _, hvw_ne, hv_inj, hw_inj⟩ := hdist
  -- Step 4: `u` satisfies every clause of `ψ`.
  refine ⟨u, ?_⟩
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  by_contra hunsat
  -- Compute `polySparsity (R_k(Az+b)) = (d₄ + 1)^3`.
  have hwf : (ψ.clauses[k]'hk).WellFormed ψ.numVars := hψ.2.2.1 _ (List.getElem_mem hk)
  let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l1.1, lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)⟩
  let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l2.1, lt_trans hwf.2.1 hwf.2.2⟩
  let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l3.1, hwf.2.2⟩
  have hu1 : u j₁ = (ψ.clauses[k]'hk).l1.2 := by
    by_contra hne; exact hunsat (Or.inl ⟨j₁.2, hne⟩)
  have hu2 : u j₂ = (ψ.clauses[k]'hk).l2.2 := by
    by_contra hne; exact hunsat (Or.inr (Or.inl ⟨j₂.2, hne⟩))
  have hu3 : u j₃ = (ψ.clauses[k]'hk).l3.2 := by
    by_contra hne; exact hunsat (Or.inr (Or.inr ⟨j₃.2, hne⟩))
  have hlit_sp : ∀ (j : Fin ψ.numVars) (a : Bool), u j = a →
      polySparsity (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)) = d₄ + 1 ∧
      (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)).vars ⊆ {w j, v j} := by
    intro j a hua
    have hact : affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j a) =
        C (β j) * X (w j) +
          C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
               else (if u j then -1 else 1) + (if a then -1 else 1))) * α j) * X (v j) := by
      have hbx := (ht j).1
      have hby := (ht j).2.1
      have hAx := (ht j).2.2.2.2.1
      have hAy := (ht j).2.2.2.2.2
      rw [etLitForm_eq]
      dsimp only [v, w, α, β, u]
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, map_add, map_mul, affineSubst_X, hbx, hby,
          map_zero, add_zero, ← linearSubst_X_eq, hAx, hAy]
        have ha_eq : (if a = true then (-1 : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) else 1) =
            C (if a = true then (-1 : F) else 1) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]
        ring
      · simp only [h2, ↓reduceIte, map_add, map_mul, affineSubst_X, hbx, hby,
          map_zero, add_zero, ← linearSubst_X_eq, hAx, hAy]
        have ha_eq : (if a = true then (1 : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) else 0) =
            C (if a = true then (1 : F) else 0) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]
        ring
    have hγ : ((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
        else (if u j then -1 else 1) + (if a then -1 else 1)) * α j) ≠ 0 := by
      refine mul_ne_zero ?_ (ht j).2.2.1
      subst hua
      cases h2 : isChar2 <;> cases u j
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢
        simpa [one_add_one_eq_two] using hchar
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢
        have : (-1 : F) + -1 = -(2 : F) := by ring
        rw [this]; exact neg_ne_zero.2 hchar
      · simp
      · simp
    rw [map_pow, hact]
    have hne_wv : w j ≠ v j := (hvw_ne j j).symm
    have hβj : β j ≠ 0 := (ht j).2.2.2.1
    refine ⟨?_, ?_⟩
    · have hℓ : IsLinearForm (C (β j) * X (w j) +
          C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
               else (if u j then -1 else 1) + (if a then -1 else 1))) * α j) * X (v j)) := by
        have : C (β j) * X (w j) +
            C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
                 else (if u j then -1 else 1) + (if a then -1 else 1))) * α j) * X (v j) =
            ∑ z ∈ ({w j, v j} : Finset _), C (if z = w j then β j else
              ((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
                else (if u j then -1 else 1) + (if a then -1 else 1))) * α j) * X z := by
          rw [Finset.sum_pair hne_wv]; simp [hne_wv.symm]
        rw [this]; exact isLinearForm_sum_C_mul_X _ _
      have hsp2 : polySparsity (C (β j) * X (w j) +
          C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
               else (if u j then -1 else 1) + (if a then -1 else 1))) * α j) * X (v j)) = 2 := by
        have hdisj : Disjoint (C (β j) * X (w j) : MvPolynomial (Fin (2 * ψ.numVars + 1)) F).support
            (C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
                 else (if u j then -1 else 1) +
                   (if a then -1 else 1))) * α j) * X (v j)).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
            MvPolynomial.support_monomial]
          simp only [hβj, hγ, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin (2 * ψ.numVars + 1) →₀ ℕ => f (w j)) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_wv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_eq_card_support, polySparsity_eq_card_support,
          MvPolynomial.support_monomial, MvPolynomial.support_monomial]
        simp only [hβj, hγ, ↓reduceIte, Finset.card_singleton]
      exact polySparsity_linearForm_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp2) hg4
    · intro z hz
      have hsub := (MvPolynomial.vars_pow _ _).trans (MvPolynomial.vars_add_subset _ _) hz
      rcases Finset.mem_union.1 hsub with h1 | h2
      · have := MvPolynomial.vars_mul _ _ h1
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this
        simp [this]
      · have := MvPolynomial.vars_mul _ _ h2
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this
        simp [this]
  have hj12 : j₁ ≠ j₂ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hwf.1; omega
  have hj13 : j₁ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₃] at this
    have := hwf.1; have := hwf.2.1; omega
  have hj23 : j₂ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hwf.2.1; omega
  have h1 := hlit_sp j₁ _ hu1
  have h2 := hlit_sp j₂ _ hu2
  have h3 := hlit_sp j₃ _ hu3
  have hdisj12 : Disjoint
      (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₄)).vars
      (affineSubst A b
        (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₄)).vars := by
    refine Disjoint.mono h1.2 h2.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm, hw_inj.ne hj12, hv_inj.ne hj12]
  have hdisj12_3 : Disjoint
      (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₄) *
        affineSubst A b
          (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₄)).vars
      (affineSubst A b
        (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k]'hk).l3.2 ^ d₄)).vars := by
    refine Disjoint.mono
      ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union h1.2 h2.2)) h3.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm,
      hw_inj.ne hj13, hv_inj.ne hj13, hw_inj.ne hj23, hv_inj.ne hj23]
  have hRk_sp : polySparsity (affineSubst A b
      (etAffR isChar2 ψ.numVars d₄ k (ψ.clauses[k]'hk) hwf)) = (d₄ + 1) ^ 3 := by
    rw [etAffR_eq, map_mul, map_pow, hx0_aff, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, polySparsity_monomial_mul _ (pow_ne_zero _ hc₀),
      map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12, h1.1, h2.1, h3.1]
    ring
  have hsumQ_ge : ψ.numVars * (d₃ + 3) ≤
      ∑ i : Fin ψ.numVars,
        (polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
         polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
         polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i))) := by
    calc ψ.numVars * (d₃ + 3) = ∑ _i : Fin ψ.numVars, (d₃ + 3) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hqi_all i).1
  have hsumR_ge : (d₄ + 1) ^ 3 ≤
      ∑ l : Fin ψ.clauses.length,
        polySparsity (affineSubst A b
          (etAffR isChar2 ψ.numVars d₄ l.1 (ψ.clauses[l.1]'l.2)
            (hψ.2.2.1 _ (List.getElem_mem l.2)))) := by
    have hle_single := Finset.single_le_sum
      (f := fun l : Fin ψ.clauses.length =>
        polySparsity (affineSubst A b
          (etAffR isChar2 ψ.numVars d₄ l.1 (ψ.clauses[l.1]'l.2)
            (hψ.2.2.1 _ (List.getElem_mem l.2)))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))
    exact hRk_sp.ge.trans hle_single
  rw [etTargetS_eq] at hle
  have hmlt : ψ.clauses.length * (d₄ + 1) ^ 2 < (d₄ + 1) ^ 3 := by
    calc ψ.clauses.length * (d₄ + 1) ^ 2
        ≤ d₄ * (d₄ + 1) ^ 2 := Nat.mul_le_mul_right _ hd4
      _ < (d₄ + 1) * (d₄ + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d₄) (by positivity)
      _ = (d₄ + 1) ^ 3 := by ring
  omega

end ReverseDirection

/-! ### Constructive sparse representation, canonicality, and polynomial-time reduction -/

section ConstructiveReduction

/-- Constructive term list for one literal factor `etLitForm isChar2 n j a ^ d₄`. -/
def etAffLitTerms (isChar2 : Bool) (d₄ : ℕ) (lit : ℕ × Bool) : List (ℤ × List (ℕ × ℕ)) :=
  if isChar2 then
    if lit.2 then binomTwoVarTerms false (2 * lit.1 + 1) (2 * lit.1 + 2) d₄
    else [(1, cleanExps [(2 * lit.1 + 1, d₄)])]
  else
    binomTwoVarTerms lit.2 (2 * lit.1 + 1) (2 * lit.1 + 2) d₄

@[fun_prop]
theorem computableInPolyTime_etAffLitTerms (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × Bool) => etAffLitTerms isChar2 p.1 p.2)
      (encPair encUnary (encPair encUnary encBool))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  unfold etAffLitTerms
  let encP := encPair encUnary (encPair encUnary encBool)
  cases isChar2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have harg : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => ((p.2.2, 2 * p.2.1 + 1), (2 * p.2.1 + 2, p.1)))
        encP (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_binomTwoVarTerms.comp harg
  · simp only [↓reduceIte]
    have hcond : ComputableInPolyTime (fun p : ℕ × (ℕ × Bool) => p.2.2) encP encBool := by
      fun_prop
    have hthen : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => binomTwoVarTerms false (2 * p.2.1 + 1) (2 * p.2.1 + 2) p.1)
        encP (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
      have harg : ComputableInPolyTime
          (fun p : ℕ × (ℕ × Bool) => ((false, 2 * p.2.1 + 1), (2 * p.2.1 + 2, p.1)))
          encP (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_binomTwoVarTerms.comp harg
    have helse : ComputableInPolyTime
        (fun p : ℕ × (ℕ × Bool) => [((1 : ℤ), cleanExps [(2 * p.2.1 + 1, p.1)])])
        encP (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by fun_prop
    exact ComputableInPolyTime.ite hcond hthen helse

/-- Constructive sparse representation of `etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ`. -/
@[expose] def etAffSparsePoly (isChar2 : Bool) (d₁ d₂ d₃ d₄ : ℕ) (ψ : Norm3CNF) : SparsePoly ℤ :=
  let n := ψ.numVars
  let qTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range n).flatMap fun i =>
      [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])] ++
      mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
        (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃) ++
      (if isChar2 then
        [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (d₂ + 1)), (2 * i + 1, d₃)])]
       else
        mulLeftExpsTerms [(0, (3 * i + 3) * (d₂ + 1))]
          (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) d₃))
  let rTerms : List (ℤ × List (ℕ × ℕ)) :=
    ψ.clauses.zipIdx.flatMap fun ck =>
      mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
        (prodTerms (etAffLitTerms isChar2 d₄ ck.1.l1)
          (prodTerms (etAffLitTerms isChar2 d₄ ck.1.l2) (etAffLitTerms isChar2 d₄ ck.1.l3)))
  ⟨2 * n + 1, [((1 : ℤ), cleanExps [(0, d₁)])] ++ qTerms ++ rTerms⟩

private theorem computableInPolyTime_etAffQBody (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [((1 : ℤ), cleanExps [(0, (3 * p.2 + 1) * (p.1.1 + 1)), (2 * p.2 + 2, p.1.1)])] ++
        mulLeftExpsTerms [(0, (3 * p.2 + 2) * (p.1.1 + 1))]
          (binomTwoVarTerms false (2 * p.2 + 1) (2 * p.2 + 2) p.1.2) ++
        (if isChar2 then
          [((1 : ℤ), cleanExps [(0, (3 * p.2 + 3) * (p.1.1 + 1)), (2 * p.2 + 1, p.1.2)])]
         else
          mulLeftExpsTerms [(0, (3 * p.2 + 3) * (p.1.1 + 1))]
            (binomTwoVarTerms true (2 * p.2 + 1) (2 * p.2 + 2) p.1.2)))
      (encPair (encPair encUnary encUnary) encUnary)
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hq1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [((1 : ℤ), cleanExps [(0, (3 * p.2 + 1) * (p.1.1 + 1)), (2 * p.2 + 2, p.1.1)])])
      encQ (encList encT) := by fun_prop
  have hb2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => binomTwoVarTerms false (2 * p.2 + 1) (2 * p.2 + 2) p.1.2)
      encQ (encList encT) := by
    have harg : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => ((false, 2 * p.2 + 1), (2 * p.2 + 2, p.1.2)))
        encQ (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_binomTwoVarTerms.comp harg
  have hq2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        mulLeftExpsTerms [(0, (3 * p.2 + 2) * (p.1.1 + 1))]
          (binomTwoVarTerms false (2 * p.2 + 1) (2 * p.2 + 2) p.1.2))
      encQ (encList encT) := by
    have hpre : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => [(0, (3 * p.2 + 2) * (p.1.1 + 1))])
        encQ (encList (encPair encUnary encUnary)) := by fun_prop
    exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hb2)
  have hq3 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        if isChar2 then
          [((1 : ℤ), cleanExps [(0, (3 * p.2 + 3) * (p.1.1 + 1)), (2 * p.2 + 1, p.1.2)])]
        else
          mulLeftExpsTerms [(0, (3 * p.2 + 3) * (p.1.1 + 1))]
            (binomTwoVarTerms true (2 * p.2 + 1) (2 * p.2 + 2) p.1.2))
      encQ (encList encT) := by
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb3 : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × ℕ => binomTwoVarTerms true (2 * p.2 + 1) (2 * p.2 + 2) p.1.2)
          encQ (encList encT) := by
        have harg : ComputableInPolyTime
            (fun p : (ℕ × ℕ) × ℕ => ((true, 2 * p.2 + 1), (2 * p.2 + 2, p.1.2)))
            encQ (encPair (encPair encBool encUnary) (encPair encUnary encUnary)) := by fun_prop
        exact computableInPolyTime_binomTwoVarTerms.comp harg
      have hpre : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × ℕ => [(0, (3 * p.2 + 3) * (p.1.1 + 1))])
          encQ (encList (encPair encUnary encUnary)) := by fun_prop
      exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hb3)
    · simp only [↓reduceIte]; fun_prop
  have h12 := (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hq1 hq2)
  exact (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair h12 hq3)

private theorem computableInPolyTime_etAffRBody (isChar2 : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) =>
        mulLeftExpsTerms [(0, (p.2.2 + 1) * (3 * p.1 + 1))]
          (prodTerms (etAffLitTerms isChar2 p.1 p.2.1.l1)
            (prodTerms (etAffLitTerms isChar2 p.1 p.2.1.l2)
              (etAffLitTerms isChar2 p.1 p.2.1.l3))))
      (encPair encUnary (encPair encNorm3Clause encUnary))
      (encList (encPair encIntBin (encList (encPair encUnary encUnary)))) := by
  let encR := encPair encUnary (encPair encNorm3Clause encUnary)
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hl1 : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => etAffLitTerms isChar2 p.1 p.2.1.l1)
      encR (encList encT) := by
    have ha : ComputableInPolyTime (fun p : ℕ × (Norm3Clause × ℕ) => (p.1, p.2.1.l1))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_etAffLitTerms isChar2).comp ha
  have hl2 : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => etAffLitTerms isChar2 p.1 p.2.1.l2)
      encR (encList encT) := by
    have ha : ComputableInPolyTime (fun p : ℕ × (Norm3Clause × ℕ) => (p.1, p.2.1.l2))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_etAffLitTerms isChar2).comp ha
  have hl3 : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => etAffLitTerms isChar2 p.1 p.2.1.l3)
      encR (encList encT) := by
    have ha : ComputableInPolyTime (fun p : ℕ × (Norm3Clause × ℕ) => (p.1, p.2.1.l3))
        encR (encPair encUnary (encPair encUnary encBool)) := by fun_prop
    exact (computableInPolyTime_etAffLitTerms isChar2).comp ha
  have hp23 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl2 hl3)
  have hp123 := computableInPolyTime_prodTerms_unary.comp (ComputableInPolyTime.pair hl1 hp23)
  have hpre : ComputableInPolyTime
      (fun p : ℕ × (Norm3Clause × ℕ) => [(0, (p.2.2 + 1) * (3 * p.1 + 1))])
      encR (encList (encPair encUnary encUnary)) := by fun_prop
  exact computableInPolyTime_mulLeftExpsTerms_unary.comp (ComputableInPolyTime.pair hpre hp123)

theorem computableInPolyTime_etAffSparsePoly (isChar2 : Bool) :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        etAffSparsePoly isChar2 x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF)
      (encSparsePolyUnary ℤ encIntBin) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF
  let encT := encPair encIntBin (encList (encPair encUnary encUnary))
  have hvars : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => 2 * x.2.numVars + 1) encIn encUnary := by
    fun_prop
  have hhead : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => [((1 : ℤ), cleanExps [(0, x.1.1.1)])])
      encIn (encList encT) := by fun_prop
  have hqEnv : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => (x.1.1.2, x.1.2.1))
      encIn (encPair encUnary encUnary) := by fun_prop
  have hqList : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => List.range x.2.numVars)
      encIn (encList encUnary) := by fun_prop
  have hq : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (List.range x.2.numVars).flatMap fun i =>
          [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (x.1.1.2 + 1)), (2 * i + 2, x.1.1.2)])] ++
          mulLeftExpsTerms [(0, (3 * i + 2) * (x.1.1.2 + 1))]
            (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) x.1.2.1) ++
          (if isChar2 then
            [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (x.1.1.2 + 1)), (2 * i + 1, x.1.2.1)])]
           else
            mulLeftExpsTerms [(0, (3 * i + 3) * (x.1.1.2 + 1))]
              (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) x.1.2.1)))
      encIn (encList encT) :=
    ComputableInPolyTime.flatMapWith (computableInPolyTime_etAffQBody isChar2) hqEnv hqList
  have hzip : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => x.2.clauses.zipIdx)
      encIn (encList (encPair encNorm3Clause encUnary)) :=
    (ComputableInPolyTime.zipIdx encNorm3Clause).comp (by fun_prop)
  have hrEnv : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => x.1.2.2) encIn encUnary := by fun_prop
  have hr : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        x.2.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * x.1.2.2 + 1))]
            (prodTerms (etAffLitTerms isChar2 x.1.2.2 ck.1.l1)
              (prodTerms (etAffLitTerms isChar2 x.1.2.2 ck.1.l2)
                (etAffLitTerms isChar2 x.1.2.2 ck.1.l3))))
      encIn (encList encT) :=
    ComputableInPolyTime.flatMapWith (computableInPolyTime_etAffRBody isChar2) hrEnv hzip
  have hterms : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (etAffSparsePoly isChar2 x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2).terms)
      encIn (encList encT) := by
    have h1 := (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair hhead hq)
    exact (ComputableInPolyTime.listAppend encT).comp (ComputableInPolyTime.pair h1 hr)
  exact encSparsePolyUnary_mk_polyTime ℤ encIntBin hvars hterms

/-- Semantic evaluation: `(etAffSparsePoly isChar2 d₁ d₂ d₃ d₄ ψ).toMvPolynomial Int.cast` equals
`etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ`. -/
theorem toMvPolynomial_etAffSparsePoly {R : Type*} [CommRing R]
    (isChar2 : Bool) (d₁ d₂ d₃ d₄ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    (etAffSparsePoly isChar2 d₁ d₂ d₃ d₄ ψ).toMvPolynomial (Int.cast : ℤ → R) =
      etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ := by
  set n := ψ.numVars
  have hsingle : ∀ (l : List (ℕ × ℕ)),
      (⟨2 * n + 1, [((1 : ℤ), cleanExps l)]⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        monomial (SparsePoly.expsToFinsupp (2 * n + 1) l) 1 := by
    intro l
    rw [SparsePoly.toMvPolynomial_cons, SparsePoly.toMvPolynomial_nil, add_zero,
      SparsePoly.termToMvPolynomial_eq_monomial, expsToFinsupp_cleanExps, Int.cast_one]
  have hX0pow : ∀ (e : ℕ),
      monomial (SparsePoly.expsToFinsupp (2 * n + 1) [(0, e)]) (1 : R) =
        X (etIdxX0 n) ^ e := by
    intro e
    rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left (by omega : 0 < 2 * n + 1), MvPolynomial.X_pow_eq_monomial]
    rfl
  have hlit_eval : ∀ (j : Fin n) (a : Bool),
      (⟨2 * n + 1, etAffLitTerms isChar2 d₄ (j.1, a)⟩ : SparsePoly ℤ).toMvPolynomial
        (Int.cast : ℤ → R) =
        etLitForm isChar2 n j a ^ d₄ := by
    intro j a
    have hy : 2 * j.1 + 1 < 2 * n + 1 := by omega
    have hx : 2 * j.1 + 2 < 2 * n + 1 := by omega
    rw [etAffLitTerms, etLitForm_eq]
    cases isChar2
    · change (⟨2 * n + 1, binomTwoVarTerms a (2 * j.1 + 1) (2 * j.1 + 2) d₄⟩ :
          SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toMvPolynomial_binomTwoVarTerms hy hx]
      rfl
    · simp only [↓reduceIte]
      cases a
      · change (⟨2 * n + 1, [((1 : ℤ), cleanExps [(2 * j.1 + 1, d₄)])]⟩ :
            SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        rw [hsingle, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
          dite_eq_left hy, MvPolynomial.X_pow_eq_monomial]
        rfl
      · change (⟨2 * n + 1, binomTwoVarTerms false (2 * j.1 + 1) (2 * j.1 + 2) d₄⟩ :
            SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        simp only [↓reduceIte, one_mul]
        rw [toMvPolynomial_binomTwoVarTerms hy hx]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rfl
  -- Evaluate flatMap over `List.range` and `List.zipIdx`.
  have hflat : ∀ {α : Type} (l : List α) (f : α → List (ℤ × List (ℕ × ℕ))),
      (⟨2 * n + 1, l.flatMap f⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) =
        (l.map fun a => (⟨2 * n + 1, f a⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ →
          R)).sum := by
    intro α l f
    induction l with
    | nil =>
      change (⟨2 * n + 1, []⟩ : SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = 0
      exact SparsePoly.toMvPolynomial_nil (Int.cast : ℤ → R) (2 * n + 1)
    | cons a as ih =>
      rw [List.flatMap_cons, SparsePoly.toMvPolynomial_append, ih, List.map_cons, List.sum_cons]
  have hQ_term : ∀ (i : Fin n),
      (⟨2 * n + 1,
        [((1 : ℤ), cleanExps [(0, (3 * i.1 + 1) * (d₂ + 1)), (2 * i.1 + 2, d₂)])] ++
        mulLeftExpsTerms [(0, (3 * i.1 + 2) * (d₂ + 1))]
          (binomTwoVarTerms false (2 * i.1 + 1) (2 * i.1 + 2) d₃) ++
        (if isChar2 then
          [((1 : ℤ), cleanExps [(0, (3 * i.1 + 3) * (d₂ + 1)), (2 * i.1 + 1, d₃)])]
         else
          mulLeftExpsTerms [(0, (3 * i.1 + 3) * (d₂ + 1))]
            (binomTwoVarTerms true (2 * i.1 + 1) (2 * i.1 + 2) d₃))⟩ : SparsePoly ℤ).toMvPolynomial
        (Int.cast : ℤ → R) =
        etAffQ isChar2 n d₂ d₃ i := by
    intro i
    have hy : 2 * i.1 + 1 < 2 * n + 1 := by omega
    have hx : 2 * i.1 + 2 < 2 * n + 1 := by omega
    rw [SparsePoly.toMvPolynomial_append, SparsePoly.toMvPolynomial_append, hsingle,
      toMvPolynomial_mulLeftExpsTerms, hX0pow, toMvPolynomial_binomTwoVarTerms hy hx, etAffQ_eq]
    congr 1
    · congr 1
      · rw [SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
          SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < 2 * n + 1),
          dite_eq_left hx, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
          ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, etAffQ1_eq]
        rfl
      · rw [etAffQ2_eq]
        have hy_eq : (⟨2 * i.1 + 1, hy⟩ : Fin (2 * n + 1)) = etIdxY n i :=
          Fin.ext (etIdxY_val n i).symm
        have hx_eq : (⟨2 * i.1 + 2, hx⟩ : Fin (2 * n + 1)) = etIdxX n i :=
          Fin.ext (etIdxX_val n i).symm
        rw [hy_eq, hx_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · cases isChar2
      · change (⟨2 * n + 1, mulLeftExpsTerms [(0, (3 * i.1 + 3) * (d₂ + 1))]
            (binomTwoVarTerms true (2 * i.1 + 1) (2 * i.1 + 2) d₃)⟩ :
          SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        rw [toMvPolynomial_mulLeftExpsTerms, hX0pow, toMvPolynomial_binomTwoVarTerms hy hx,
          etAffQ3_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
        rfl
      · change (⟨2 * n + 1,
            [((1 : ℤ), cleanExps [(0, (3 * i.1 + 3) * (d₂ + 1)), (2 * i.1 + 1, d₃)])]⟩ :
          SparsePoly ℤ).toMvPolynomial (Int.cast : ℤ → R) = _
        rw [hsingle, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
          SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < 2 * n + 1),
          dite_eq_left hy, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
          ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, etAffQ3_eq]
        simp only [↓reduceIte]
        rfl
  dsimp only [etAffSparsePoly]
  rw [SparsePoly.toMvPolynomial_append, SparsePoly.toMvPolynomial_append,
    hsingle, hX0pow, hflat, hflat, etAffPoly_eq]
  congr 1
  · congr 1
    -- Show list sum over `List.range n` matches `∑ i : Fin n, etAffQ ...`
    rw [Fin.sum_univ_def]
    have hrange : ∀ (k : ℕ) (hk : k ≤ n) (g : ℕ → MvPolynomial (Fin (2 * n + 1)) R),
        ((List.range k).map g).sum =
          ((List.finRange k).map fun i : Fin k => g i.1).sum := by
      intro k _ g
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih (by omega), List.finRange_succ_last, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, List.map_map]
        rfl
    rw [hrange n le_rfl]
    congr 1
    rw [List.map_congr_left]
    intro i _
    exact hQ_term i
  · -- Show list sum over `ψ.clauses.zipIdx` matches `∑ k : Fin ψ.clauses.length, etAffR ...`
    have hzip_sum : ∀ (l : List Norm3Clause) (off : ℕ)
        (g : Norm3Clause × ℕ → MvPolynomial (Fin (2 * n + 1)) R),
        ((l.zipIdx off).map g).sum =
          ∑ k : Fin l.length, g (l[k.1]'k.2, off + k.1) := by
      intro l
      induction l with
      | nil => intro off g; simp
      | cons c cs ih =>
        intro off g
        rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (off + 1)]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
          add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hzip_sum ψ.clauses 0]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := hψ _ (List.getElem_mem k.2)
    rw [toMvPolynomial_mulLeftExpsTerms, hX0pow, toMvPolynomial_prodTerms, toMvPolynomial_prodTerms,
      etAffR_eq]
    simp only [zero_add]
    congr 1
    rw [← mul_assoc]
    have hl1 := hlit_eval
      ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
      (ψ.clauses[k.1]'k.2).l1.2
    have hl2 := hlit_eval
      ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hc.2.1 hc.2.2⟩
      (ψ.clauses[k.1]'k.2).l2.2
    have hl3 := hlit_eval ⟨(ψ.clauses[k.1]'k.2).l3.1, hc.2.2⟩ (ψ.clauses[k.1]'k.2).l3.2
    rw [hl1, hl2, hl3]

/-- Canonicality of `etAffSparsePoly` over any field `F` when `d₁, d₂, d₃, d₄` satisfy the
constraints and `GoodBinomDeg F dᵢ`. -/
theorem isCanonicalSparseRep_etAffSparsePoly {F : Type*} [Field F]
    {isChar2 : Bool} {d₁ d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hd1 : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁)
    (hd2 : 2 * d₃ ≤ d₂)
    (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    (hg3 : GoodBinomDeg F d₃) (hg4 : GoodBinomDeg F d₄) :
    (etAffSparsePoly isChar2 d₁ d₂ d₃ d₄ ψ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
  set n := ψ.numVars
  set m := ψ.clauses.length
  set N := 2 * n + 1
  have hd3_pos : 0 < d₃ := by omega
  have hd2_pos : 0 < d₂ := by omega
  have hd1_pos : 0 < d₁ := by omega
  -- Helper: canonicality of a single `(1, cleanExps l)` term.
  have hcanon_single : ∀ (l : List (ℕ × ℕ)),
      (∀ e ∈ l, e.1 < N) → (l.map Prod.fst).Pairwise (· < ·) →
      (⟨N, [((1 : ℤ), cleanExps l)]⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) := by
    intro l hlt hsort
    rw [SparsePoly.isCanonicalSparseRep_iff]
    refine ⟨fun t ht => ?_, by simp⟩
    rcases List.mem_singleton.1 ht with rfl
    refine ⟨by simp, fun e he => ⟨hlt e (cleanExps_mem_pos he).1, (cleanExps_mem_pos he).2⟩,
      cleanExps_pairwise_lt hsort⟩
  -- Helper: `x₀`-degree of any term in `mulLeftExpsTerms [(0, e₀)] ts` when `ts` avoids var `0`.
  have hx0_of_mulLeft : ∀ (e₀ : ℕ) (ts : List (ℤ × List (ℕ × ℕ))),
      (∀ t ∈ ts, ∀ e ∈ t.2, 1 ≤ e.1) →
      ∀ t ∈ mulLeftExpsTerms [(0, e₀)] ts,
        SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) = e₀ := by
    intro e₀ ts hge t ht
    obtain ⟨u, hu, rfl⟩ := mem_mulLeftExpsTerms_iff.1 ht
    rw [SparsePoly.expsToFinsupp_append, expsToFinsupp_cleanExps,
      SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil, add_zero,
      dite_eq_left (by omega : 0 < N), Finsupp.add_apply,
      expsToFinsupp_apply_of_not_mem N (fun e he => by
        have := hge u hu e he; rw [etIdxX0_val]; omega),
      add_zero]
    exact Finsupp.single_eq_same
  -- Canonicality + `x₀`-degree bounds for the `Q`-block.
  let qOne : ℕ → List (ℤ × List (ℕ × ℕ)) := fun i =>
    [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])] ++
    mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
      (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃) ++
    (if isChar2 then
      [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (d₂ + 1)), (2 * i + 1, d₃)])]
     else
      mulLeftExpsTerms [(0, (3 * i + 3) * (d₂ + 1))]
        (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) d₃))
  have hqOne_canon : ∀ i < n,
      (⟨N, qOne i⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ qOne i,
        (3 * i + 1) * (d₂ + 1) ≤ SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) ∧
        SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) ≤ (3 * i + 3) * (d₂ + 1) := by
    intro i hi
    have hy : 2 * i + 1 < N := by omega
    have hx : 2 * i + 2 < N := by omega
    have hbinom_ge1 : ∀ (s : Bool), ∀ t ∈ binomTwoVarTerms s (2 * i + 1) (2 * i + 2) d₃,
        ∀ e ∈ t.2, 1 ≤ e.1 := by
      intro s t ht e he
      rcases mem_binomTwoVarTerms_vars ht he with h | h <;> omega
    have h1 : (⟨N, [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])]⟩ :
        SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) :=
      hcanon_single _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                          rcases he with rfl | rfl <;> omega) (by simp)
    have h2 : (⟨N, mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
        (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃)⟩ : SparsePoly ℤ).IsCanonicalSparseRep
        F (Int.cast : ℤ → F) :=
      isCanonicalSparseRep_mulLeftExpsTerms (cut := 1)
        (isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg3 false)
        (by intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨by omega, by omega⟩)
        (by simp) (hbinom_ge1 false)
    have h3 : (⟨N, if isChar2 then
          [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (d₂ + 1)), (2 * i + 1, d₃)])]
        else
          mulLeftExpsTerms [(0, (3 * i + 3) * (d₂ + 1))]
            (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) d₃)⟩ : SparsePoly ℤ).IsCanonicalSparseRep
        F (Int.cast : ℤ → F) := by
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isCanonicalSparseRep_mulLeftExpsTerms (cut := 1)
          (isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg3 true)
          (by intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨by omega,
            by omega⟩)
          (by simp) (hbinom_ge1 true)
      · simp only [↓reduceIte]
        refine hcanon_single _ (fun e he => ?_) (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega
    have hx0_1 : ∀ t ∈ [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])],
        SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) = (3 * i + 1) * (d₂ + 1) := by
      intro t ht; rcases List.mem_singleton.1 ht with rfl
      rw [expsToFinsupp_cleanExps, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
        SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < N), dite_eq_left hx,
        Finsupp.add_apply]
      have h1 : (Finsupp.single (⟨0, by omega⟩ : Fin N) ((3 * i + 1) * (d₂ + 1))) (etIdxX0 n) =
          (3 * i + 1) * (d₂ + 1) := Finsupp.single_eq_same
      have h2 : (Finsupp.single (⟨2 * i + 2, hx⟩ : Fin N) d₂) (etIdxX0 n) = 0 :=
        Finsupp.single_eq_of_ne (fun h => by
          have := congrArg Fin.val h; rw [etIdxX0_val] at this; dsimp only at this; omega)
      rw [h1, h2, add_zero]
    have hx0_2 := hx0_of_mulLeft ((3 * i + 2) * (d₂ + 1)) _ (hbinom_ge1 false)
    have hx0_3 : ∀ t ∈ (if isChar2 then
          [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (d₂ + 1)), (2 * i + 1, d₃)])]
        else
          mulLeftExpsTerms [(0, (3 * i + 3) * (d₂ + 1))]
            (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) d₃)),
        SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) = (3 * i + 3) * (d₂ + 1) := by
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hx0_of_mulLeft ((3 * i + 3) * (d₂ + 1)) _ (hbinom_ge1 true)
      · simp only [↓reduceIte]
        intro t ht; rcases List.mem_singleton.1 ht with rfl
        rw [expsToFinsupp_cleanExps, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_cons,
          SparsePoly.expsToFinsupp_nil, add_zero, dite_eq_left (by omega : 0 < N), dite_eq_left hy,
          Finsupp.add_apply]
        have h1 : (Finsupp.single (⟨0, by omega⟩ : Fin N) ((3 * i + 3) * (d₂ + 1))) (etIdxX0 n) =
            (3 * i + 3) * (d₂ + 1) := Finsupp.single_eq_same
        have h2 : (Finsupp.single (⟨2 * i + 1, hy⟩ : Fin N) d₃) (etIdxX0 n) = 0 :=
          Finsupp.single_eq_of_ne (fun h => by
            have := congrArg Fin.val h; rw [etIdxX0_val] at this; dsimp only at this; omega)
        rw [h1, h2, add_zero]
    have h12 := isCanonicalSparseRep_append h1 h2 fun t₁ ht₁ t₂ ht₂ hEq => by
      have := congrArg (fun f : Fin N →₀ ℕ => f (etIdxX0 n)) hEq
      rw [hx0_1 t₁ ht₁, hx0_2 t₂ ht₂] at this; nlinarith
    have h123 := isCanonicalSparseRep_append h12 h3 fun t₁ ht₁ t₂ ht₂ hEq => by
      have := congrArg (fun f : Fin N →₀ ℕ => f (etIdxX0 n)) hEq
      rw [hx0_3 t₂ ht₂] at this
      rcases List.mem_append.1 ht₁ with h | h
      · rw [hx0_1 t₁ h] at this; nlinarith
      · rw [hx0_2 t₁ h] at this; nlinarith
    refine ⟨h123, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with h | h
    · rcases List.mem_append.1 h with h' | h'
      · rw [hx0_1 t h']; exact ⟨le_rfl, by nlinarith⟩
      · rw [hx0_2 t h']; exact ⟨by nlinarith, by nlinarith⟩
    · rw [hx0_3 t h]; exact ⟨by nlinarith, le_rfl⟩
  -- Inductively combine `(List.range k).flatMap qOne`.
  have hQ_block : ∀ k ≤ n,
      (⟨N, (List.range k).flatMap qOne⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ (List.range k).flatMap qOne,
        d₂ + 1 ≤ SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) ∧
        SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) ≤ 3 * k * (d₂ + 1) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by rw [SparsePoly.isCanonicalSparseRep_iff]; simp, by simp⟩
    | succ k ih =>
      obtain ⟨hprev, hprev_bd⟩ := ih (by omega)
      obtain ⟨hcur, hcur_bd⟩ := hqOne_canon k (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨isCanonicalSparseRep_append hprev hcur fun t₁ ht₁ t₂ ht₂ hEq => ?_, fun t ht => ?_⟩
      · have hAt := congrArg (fun f : Fin N →₀ ℕ => f (etIdxX0 n)) hEq
        have := hprev_bd t₁ ht₁; have := hcur_bd t₂ ht₂; nlinarith
      · rcases List.mem_append.1 ht with h | h
        · have := hprev_bd t h; exact ⟨this.1, by nlinarith⟩
        · have := hcur_bd t h; exact ⟨by nlinarith, by nlinarith⟩
  -- Canonicality + `x₀`-degree for `R_k` terms.
  have hlit_canon : ∀ (j : ℕ) (a : Bool), j < n →
      (⟨N, etAffLitTerms isChar2 d₄ (j, a)⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ →
        F) ∧
      ∀ t ∈ etAffLitTerms isChar2 d₄ (j, a), ∀ e ∈ t.2, 2 * j + 1 ≤ e.1 ∧ e.1 ≤ 2 * j + 2 := by
    intro j a hj
    have hy : 2 * j + 1 < N := by omega
    have hx : 2 * j + 2 < N := by omega
    have hbin_bd : ∀ (s : Bool), ∀ t ∈ binomTwoVarTerms s (2 * j + 1) (2 * j + 2) d₄,
        ∀ e ∈ t.2, 2 * j + 1 ≤ e.1 ∧ e.1 ≤ 2 * j + 2 := by
      intro s t ht e he
      rcases mem_binomTwoVarTerms_vars ht he with h | h <;> omega
    rw [etAffLitTerms]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg4 a, hbin_bd a⟩
    · simp only [↓reduceIte]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hcanon_single _
          (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hy) (by simp), ?_⟩
        intro t ht e he
        rcases List.mem_singleton.1 ht with rfl
        have hmem := (cleanExps_mem_pos he).1
        simp only [List.mem_singleton] at hmem; subst hmem; omega
      · simp only [↓reduceIte]
        exact ⟨isCanonicalSparseRep_binomTwoVarTerms hy hx (by omega) hg4 false, hbin_bd false⟩
  let rOne : Norm3Clause × ℕ → List (ℤ × List (ℕ × ℕ)) := fun ck =>
    mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
      (prodTerms (etAffLitTerms isChar2 d₄ ck.1.l1)
        (prodTerms (etAffLitTerms isChar2 d₄ ck.1.l2) (etAffLitTerms isChar2 d₄ ck.1.l3)))
  have hrOne_canon : ∀ (c : Norm3Clause) (k : ℕ), c.WellFormed n →
      (⟨N, rOne (c, k)⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ rOne (c, k), SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) = (k + 1) * (3 * d₄ + 1) := by
    intro c k hc
    have h1 := hlit_canon c.l1.1 c.l1.2 (by have := hc.1; have := hc.2.1; have := hc.2.2; omega)
    have h2 := hlit_canon c.l2.1 c.l2.2 (by have := hc.2.1; have := hc.2.2; omega)
    have h3 := hlit_canon c.l3.1 c.l3.2 hc.2.2
    have h23 := isCanonicalSparseRep_prodTerms (cut := 2 * c.l3.1 + 1) h2.1 h3.1
      (fun t ht e he => by have := (h2.2 t ht e he).2; have := hc.2.1; omega)
      (fun t ht e he => (h3.2 t ht e he).1)
    have h23_ge : ∀ t ∈ prodTerms (etAffLitTerms isChar2 d₄ c.l2) (etAffLitTerms isChar2 d₄ c.l3),
        ∀ e ∈ t.2, 2 * c.l2.1 + 1 ≤ e.1 := by
      intro t ht e he
      obtain ⟨t₂, ht₂, t₃, ht₃, rfl⟩ := mem_prodTerms_iff.1 ht
      rcases List.mem_append.1 he with h | h
      · exact (h2.2 t₂ ht₂ e h).1
      · have := (h3.2 t₃ ht₃ e h).1; have := hc.2.1; omega
    have h123 := isCanonicalSparseRep_prodTerms (cut := 2 * c.l2.1 + 1) h1.1 h23
      (fun t ht e he => by have := (h1.2 t ht e he).2; have := hc.1; omega) h23_ge
    have h123_ge1 : ∀ t ∈ prodTerms (etAffLitTerms isChar2 d₄ c.l1)
        (prodTerms (etAffLitTerms isChar2 d₄ c.l2) (etAffLitTerms isChar2 d₄ c.l3)),
        ∀ e ∈ t.2, 1 ≤ e.1 := by
      intro t ht e he
      obtain ⟨t₁, ht₁, t₂₃, ht₂₃, rfl⟩ := mem_prodTerms_iff.1 ht
      rcases List.mem_append.1 he with h | h
      · have := (h1.2 t₁ ht₁ e h).1; omega
      · have := h23_ge t₂₃ ht₂₃ e h; omega
    exact ⟨isCanonicalSparseRep_mulLeftExpsTerms (cut := 1) h123
        (by intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨by omega, by omega⟩)
        (by simp) h123_ge1,
      hx0_of_mulLeft ((k + 1) * (3 * d₄ + 1)) _ h123_ge1⟩
  have hR_block : ∀ (l : List Norm3Clause) (off : ℕ),
      (∀ c ∈ l, c.WellFormed n) →
      (⟨N, (l.zipIdx off).flatMap rOne⟩ : SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
      ∀ t ∈ (l.zipIdx off).flatMap rOne,
        (off + 1) * (3 * d₄ + 1) ≤ SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) ∧
        SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) ≤ (off + l.length) * (3 * d₄ + 1) := by
    intro l
    induction l with
    | nil =>
      intro off _
      refine ⟨by rw [SparsePoly.isCanonicalSparseRep_iff]; simp, by simp⟩
    | cons c cs ih =>
      intro off hwf
      obtain ⟨hc_can, hc_x0⟩ := hrOne_canon c off (hwf c (by simp))
      obtain ⟨hcs_can, hcs_bd⟩ := ih (off + 1) (fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc'))
      rw [List.zipIdx_cons, List.flatMap_cons]
      refine ⟨isCanonicalSparseRep_append hc_can hcs_can fun t₁ ht₁ t₂ ht₂ hEq => ?_,
        fun t ht => ?_⟩
      · have hAt := congrArg (fun f : Fin N →₀ ℕ => f (etIdxX0 n)) hEq
        rw [hc_x0 t₁ ht₁] at hAt
        have := hcs_bd t₂ ht₂; nlinarith
      · rcases List.mem_append.1 ht with h | h
        · rw [hc_x0 t h, List.length_cons]; exact ⟨le_rfl, by nlinarith⟩
        · have := hcs_bd t h; rw [List.length_cons]; exact ⟨by nlinarith, by nlinarith⟩
  -- Assemble the three blocks: `[x₀^{d₁}] ++ qTerms ++ rTerms`.
  have hHead : (⟨N, [((1 : ℤ), cleanExps [(0, d₁)])]⟩ : SparsePoly ℤ).IsCanonicalSparseRep
      F (Int.cast : ℤ → F) :=
    hcanon_single _ (by intro e he; simp only [List.mem_singleton] at he; subst he; omega) (by simp)
  have hHead_x0 : ∀ t ∈ [((1 : ℤ), cleanExps [(0, d₁)])],
      SparsePoly.expsToFinsupp N t.2 (etIdxX0 n) = d₁ := by
    intro t ht; rcases List.mem_singleton.1 ht with rfl
    rw [expsToFinsupp_cleanExps, SparsePoly.expsToFinsupp_cons, SparsePoly.expsToFinsupp_nil,
      add_zero, dite_eq_left (by omega : 0 < N)]
    exact Finsupp.single_eq_same
  obtain ⟨hQ_can, hQ_bd⟩ := hQ_block n le_rfl
  obtain ⟨hR_can, hR_bd⟩ := hR_block ψ.clauses 0 hψ
  have hHQ : (⟨N, [((1 : ℤ), cleanExps [(0, d₁)])] ++ (List.range n).flatMap qOne⟩ :
      SparsePoly ℤ).IsCanonicalSparseRep F (Int.cast : ℤ → F) :=
    isCanonicalSparseRep_append hHead hQ_can fun t₁ ht₁ t₂ ht₂ hEq => by
      have hAt := congrArg (fun f : Fin N →₀ ℕ => f (etIdxX0 n)) hEq
      rw [hHead_x0 t₁ ht₁] at hAt
      have := hQ_bd t₂ ht₂; nlinarith
  have hR_lt_2d3 : m * (3 * d₄ + 1) < 2 * d₃ := by
    have h3le : 3 * d₄ + 1 ≤ 2 * (d₄ + 1) ^ 2 := by nlinarith
    have hmul : m * (3 * d₄ + 1) ≤ 2 * (m * (d₄ + 1) ^ 2) := by
      calc m * (3 * d₄ + 1) ≤ m * (2 * (d₄ + 1) ^ 2) := Nat.mul_le_mul_left m h3le
        _ = 2 * (m * (d₄ + 1) ^ 2) := by ring
    omega
  exact isCanonicalSparseRep_append hHQ hR_can fun t₁ ht₁ t₂ ht₂ hEq => by
    have hAt := congrArg (fun f : Fin N →₀ ℕ => f (etIdxX0 n)) hEq
    have hR := hR_bd t₂ ht₂
    simp only [zero_add] at hR
    dsimp only [N, m, n] at hAt hR hR_lt_2d3 hd1 hd2 hd3
    rcases List.mem_append.1 ht₁ with h | h
    · have h1 := hHead_x0 t₁ h; dsimp only [N, n] at h1; omega
    · have h2 := hQ_bd t₁ h; dsimp only [N, n] at h2; omega

/-! ### Parameter selection and Theorem 1(1) -/

/-- Round `x` up to the smallest integer of the form `p ^ k - 1 ≥ x` (when `2 ≤ p`), or return
`x` unchanged when `p = 0`. -/
def roundToGoodDeg (p x : ℕ) : ℕ :=
  if 2 ≤ p then p ^ Nat.clog p (x + 1) - 1 else x

theorem le_roundToGoodDeg (p x : ℕ) : x ≤ roundToGoodDeg p x := by
  unfold roundToGoodDeg
  split_ifs with hp
  · have hle : x + 1 ≤ p ^ Nat.clog p (x + 1) := Nat.le_pow_clog (by omega) (x + 1)
    omega
  · exact le_rfl

theorem roundToGoodDeg_le_mul (p x : ℕ) (hp : 2 ≤ p) :
    roundToGoodDeg p x ≤ p * (x + 1) := by
  unfold roundToGoodDeg
  simp only [hp, ↓reduceIte]
  by_cases h0 : Nat.clog p (x + 1) = 0
  · rw [h0, pow_zero]; omega
  · have hx1 : 1 < x + 1 := by
      by_contra hle
      have hx0 : x = 0 := by omega
      subst hx0
      simp at h0
    have hlt : p ^ (Nat.clog p (x + 1) - 1) < x + 1 :=
      Nat.pow_pred_clog_lt_self p hx1
    have hpow : p ^ Nat.clog p (x + 1) = p * p ^ (Nat.clog p (x + 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hmul : p * p ^ (Nat.clog p (x + 1) - 1) ≤ p * (x + 1) :=
      Nat.mul_le_mul_left p (le_of_lt hlt)
    omega

theorem roundToGoodDeg_eq_of_two_le {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    roundToGoodDeg p x = p ^ Nat.clog p (x + 1) - 1 := by
  simp [roundToGoodDeg, hp]

theorem roundToGoodDeg_le_max_mul (p x : ℕ) :
    roundToGoodDeg p x ≤ max 1 p * (x + 1) := by
  by_cases hp : 2 ≤ p
  · exact (roundToGoodDeg_le_mul p x hp).trans (Nat.mul_le_mul_right _ (le_max_right 1 p))
  · unfold roundToGoodDeg; simp only [hp, ↓reduceIte]
    have h1 : 1 ≤ max 1 p := le_max_left 1 p
    calc x ≤ 1 * (x + 1) := by omega
      _ ≤ max 1 p * (x + 1) := Nat.mul_le_mul_right _ h1

theorem goodBinomDeg_roundToGoodDeg (F : Type*) [Field F] (x : ℕ) :
    GoodBinomDeg F (roundToGoodDeg (ringChar F) x) := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · have h2 : 2 ≤ ringChar F := hp.two_le
    unfold roundToGoodDeg
    simp only [h2, ↓reduceIte]
    exact Or.inr ⟨ringChar F, ringChar.charP F, hp, Or.inr ⟨Nat.clog (ringChar F) (x + 1), rfl⟩⟩
  · have : CharP F 0 := by simpa [h0] using ringChar.charP F
    exact Or.inl (CharP.charP_to_charZero F)

@[fun_prop]
theorem computableInPolyTime_roundToGoodDeg (p : ℕ) :
    ComputableInPolyTime (roundToGoodDeg p) encUnary encUnary := by
  unfold roundToGoodDeg
  by_cases hp : 2 ≤ p
  · simp only [hp, ↓reduceIte]
    have hpow : ComputableInPolyTime (fun x : ℕ => p ^ Nat.clog p (x + 1)) encUnary encUnary :=
      ComputableInPolyTime.unary_pow_clog_const (by fun_prop) p p
    exact ComputableInPolyTime.unary_sub' hpow (ComputableInPolyTime.const 1)
  · simp only [hp, ↓reduceIte]
    exact ComputableInPolyTime.id'

/-- Polynomial-time reduction from `CNF ℕ` (`EUThreeSAT`) to `ETsparseSet F Int.cast` for any
fixed field characteristic `p = ringChar F` (`Appendix.tex` §A.1). -/
def etAffReduction (p : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  let ψ := normalize3CNF 1 φ
  let n := ψ.numVars
  let m := ψ.clauses.length
  let d₄ := roundToGoodDeg p m
  let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
  let d₂ := roundToGoodDeg p (2 * d₃)
  let d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
  (etAffSparsePoly (decide (p = 2)) d₁ d₂ d₃ d₄ ψ, etTargetS n m d₃ d₄)

@[fun_prop]
theorem computableInPolyTime_etAffReduction (p : ℕ) :
    ComputableInPolyTime (etAffReduction p) encCNF (encPolyNatUnary ℤ encIntBin) := by
  unfold etAffReduction
  simp only [etTargetS_eq]
  have hψ : ComputableInPolyTime (normalize3CNF 1) encCNF encNorm3CNF :=
    computableInPolyTime_normalize3CNF 1
  have hn : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).numVars) encCNF encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).clauses.length) encCNF encUnary := by
    fun_prop
  have hd4 : ComputableInPolyTime (fun φ => roundToGoodDeg p (normalize3CNF 1 φ).clauses.length)
      encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp hm
  have hd3 : ComputableInPolyTime (fun φ =>
      let m := (normalize3CNF 1 φ).clauses.length
      let d₄ := roundToGoodDeg p m
      roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)) encCNF encUnary := by
    have hinner : ComputableInPolyTime (fun φ =>
        let m := (normalize3CNF 1 φ).clauses.length
        let d₄ := roundToGoodDeg p m
        m * (d₄ + 1) ^ 2 + 1) encCNF encUnary := by
      have hsq : ComputableInPolyTime (fun φ =>
          (roundToGoodDeg p (normalize3CNF 1 φ).clauses.length + 1) ^ 2) encCNF encUnary :=
        (ComputableInPolyTime.unary_pow 2).comp (by fun_prop)
      fun_prop
    exact (computableInPolyTime_roundToGoodDeg p).comp hinner
  have hd2 : ComputableInPolyTime (fun φ =>
      let m := (normalize3CNF 1 φ).clauses.length
      let d₄ := roundToGoodDeg p m
      let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
      roundToGoodDeg p (2 * d₃)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp (by fun_prop)
  have hd1 : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let n := ψ.numVars
      let m := ψ.clauses.length
      let d₄ := roundToGoodDeg p m
      let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
      let d₂ := roundToGoodDeg p (2 * d₃)
      roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)) encCNF encUnary := by
    have h6n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hn
    have hd2_1 := ComputableInPolyTime.unary_add' hd2 (ComputableInPolyTime.const 1)
    have h6nd2 := ComputableInPolyTime.unary_mul' h6n hd2_1
    have h2d3 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd3
    have hsum1 := ComputableInPolyTime.unary_add' h6nd2 h2d3
    have hinner := ComputableInPolyTime.unary_add' hsum1 (ComputableInPolyTime.const 2)
    exact (computableInPolyTime_roundToGoodDeg p).comp hinner
  have hpoly : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let n := ψ.numVars
      let m := ψ.clauses.length
      let d₄ := roundToGoodDeg p m
      let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
      let d₂ := roundToGoodDeg p (2 * d₃)
      let d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
      etAffSparsePoly (decide (p = 2)) d₁ d₂ d₃ d₄ ψ)
      encCNF (encSparsePolyUnary ℤ encIntBin) := by
    have hin : ComputableInPolyTime (fun φ =>
        let ψ := normalize3CNF 1 φ
        let n := ψ.numVars
        let m := ψ.clauses.length
        let d₄ := roundToGoodDeg p m
        let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
        let d₂ := roundToGoodDeg p (2 * d₃)
        let d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
        (((d₁, d₂), (d₃, d₄)), ψ))
        encCNF
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF)
          := by
      have h12 : ComputableInPolyTime (fun φ =>
          let ψ := normalize3CNF 1 φ
          let n := ψ.numVars
          let m := ψ.clauses.length
          let d₄ := roundToGoodDeg p m
          let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
          let d₂ := roundToGoodDeg p (2 * d₃)
          let d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
          (d₁, d₂)) encCNF (encPair encUnary encUnary) :=
        ComputableInPolyTime.pair hd1 hd2
      have h34 : ComputableInPolyTime (fun φ =>
          let m := (normalize3CNF 1 φ).clauses.length
          let d₄ := roundToGoodDeg p m
          let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
          (d₃, d₄)) encCNF (encPair encUnary encUnary) :=
        ComputableInPolyTime.pair hd3 hd4
      have h1234 : ComputableInPolyTime (fun φ =>
          let ψ := normalize3CNF 1 φ
          let n := ψ.numVars
          let m := ψ.clauses.length
          let d₄ := roundToGoodDeg p m
          let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
          let d₂ := roundToGoodDeg p (2 * d₃)
          let d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
          ((d₁, d₂), (d₃, d₄)))
          encCNF (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
        ComputableInPolyTime.pair h12 h34
      exact ComputableInPolyTime.pair h1234 hψ
    exact (computableInPolyTime_etAffSparsePoly (decide (p = 2))).comp hin
  have hs0_u : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let n := ψ.numVars
      let m := ψ.clauses.length
      let d₄ := roundToGoodDeg p m
      let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
      1 + n * (d₃ + 3) + m * (d₄ + 1) ^ 2) encCNF encUnary := by
    have hsq : ComputableInPolyTime (fun φ =>
        (roundToGoodDeg p (normalize3CNF 1 φ).clauses.length + 1) ^ 2) encCNF encUnary :=
      (ComputableInPolyTime.unary_pow 2).comp (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.pair hpoly (ComputableInPolyTime.unary_to_binary.comp hs0_u)

/-- **Theorem 1(1) (`Results.tex:7-9`, `Theorem: ETSparse NP-hard`)**: for any field `F`, there is
a deterministic polynomial-time many-one reduction from `ThreeSAT` (and `EUThreeSAT`) to
`ETsparseSet F Int.cast`, so `ETsparseSet F Int.cast` is NP-hard over every field `F`. -/
theorem theorem_etSparse_npHard_nonHomog (F : Type*) [Field F] :
    PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      ThreeSAT (ETsparseSet F (Int.cast : ℤ → F)) ∧
    NPHard (encPolyNatUnary ℤ encIntBin) (ETsparseSet F (Int.cast : ℤ → F)) := by
  have hred : PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      EUThreeSAT (ETsparseSet F (Int.cast : ℤ → F)) := by
    refine ⟨etAffReduction (ringChar F), computableInPolyTime_etAffReduction (ringChar F), ?_⟩
    intro φ
    dsimp only [etAffReduction]
    set p := ringChar F
    set ψ := normalize3CNF 1 φ
    have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
    set n := ψ.numVars
    set m := ψ.clauses.length
    set d₄ := roundToGoodDeg p m
    set d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
    set d₂ := roundToGoodDeg p (2 * d₃)
    set d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
    have hd4 : m ≤ d₄ := le_roundToGoodDeg p m
    have hd3 : m * (d₄ + 1) ^ 2 + 1 ≤ d₃ := le_roundToGoodDeg p _
    have hd2 : 2 * d₃ ≤ d₂ := le_roundToGoodDeg p _
    have hd1 : 6 * n * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁ := le_roundToGoodDeg p _
    have hg1 : GoodBinomDeg F d₁ := goodBinomDeg_roundToGoodDeg F _
    have hg2 : GoodBinomDeg F d₂ := goodBinomDeg_roundToGoodDeg F _
    have hg3 : GoodBinomDeg F d₃ := goodBinomDeg_roundToGoodDeg F _
    have hg4 : GoodBinomDeg F d₄ := goodBinomDeg_roundToGoodDeg F _
    have hchar : if decide (p = 2) then (2 : F) = 0 else (2 : F) ≠ 0 := by
      by_cases hp2 : p = 2
      · simp only [hp2, decide_true, ↓reduceIte]
        have hcp : CharP F 2 := hp2 ▸ ringChar.charP F
        exact CharP.cast_eq_zero F 2
      · simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
        intro h2
        have hdvd : p ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
        rcases CharP.char_is_prime_or_zero F p with hp | hp0
        · have : p = 2 := (Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hp.ne_one
          exact hp2 this
        · rw [hp0] at hdvd; norm_num at hdvd
    rw [← normalize3CNF_satisfiable_iff 1 φ, mem_ETsparseSet_iff, sparseOrbitComplexity_le_iff,
      toMvPolynomial_etAffSparsePoly _ d₁ d₂ d₃ d₄ ψ hwf.2.2.1]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨etFwdMatrix (decide (p = 2)) u, 0, ?_,
        etAff_fwd_sparsity_le hwf.2.2.1 hwf.1 hchar hd1 hd2 hd3 hg3 hg4 hu⟩
      change IsUnit (etFwdMatrix (F := F) (decide (p = 2)) u).det
      rw [etFwdMatrix_det]; exact isUnit_one
    · rintro ⟨A, b, hA, hle⟩
      exact etAff_bwd_satisfiable hwf hchar hd1 hd2 hd3 hd4 hg1 hg2 hg3 hg4 hA hle
  exact ⟨polyTimeReducible_ThreeSAT_of_EUThreeSAT hred, npHard_of_polyTimeReducible_EUThreeSAT hred⟩

/-- **Theorem 1(1) for direct ring encodings**: if `(F, encF)` is a field whose `Int.cast` is
polynomial-time computable, then `ETsparseSet F id` is NP-hard under `encPolyNatUnary F encF`. -/
theorem theorem_etSparse_npHard_nonHomog_direct (F : Type) {encF : F ↪ List Bool} [Field F]
    (hcast : ComputableInPolyTime (Int.cast : ℤ → F) encIntBin encF) :
    PolyTimeReducible encCNF (encPolyNatUnary F encF) ThreeSAT (ETsparseSet F id) ∧
    NPHard (encPolyNatUnary F encF) (ETsparseSet F id) := by
  have h := theorem_etSparse_npHard_nonHomog F
  have hlift := polyTimeReducible_ETsparseSet_direct hcast
  exact ⟨h.1.trans hlift, h.2.trans hlift⟩

/-- **Observations A.3 & A.4 (`Appendix.tex:59-61`, `135-137`)**: exact sparsity of `etAffPoly`
in characteristic `≠ 2`, and sharp lower/upper bounds in characteristic `2` (for any well-formed
`ψ` whose first clause is all complemented). -/
theorem etAffPoly_sparsity_bounds {F : Type*} [Field F]
    {isChar2 : Bool} {d₁ d₂ d₃ d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1)
    (hd1 : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁)
    (hd2 : 2 * d₃ ≤ d₂)
    (hd3 : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃)
    (hg3 : GoodBinomDeg F d₃) (hg4 : GoodBinomDeg F d₄) :
    (isChar2 = false →
      polySparsity (etAffPoly (R := F) false d₁ d₂ d₃ d₄ ψ hψ.2.2.1) =
        1 + ψ.numVars * (2 * d₃ + 3) + ψ.clauses.length * (d₄ + 1) ^ 3) ∧
    (isChar2 = true →
      1 + ψ.numVars * (d₃ + 3) + (d₄ + 1) ^ 3 ≤
        polySparsity (etAffPoly (R := F) true d₁ d₂ d₃ d₄ ψ hψ.2.2.1) ∧
      polySparsity (etAffPoly (R := F) true d₁ d₂ d₃ d₄ ψ hψ.2.2.1) ≤
        1 + ψ.numVars * (d₃ + 3) + ψ.clauses.length * (d₄ + 1) ^ 3) := by
  have hcan := isCanonicalSparseRep_etAffSparsePoly (F := F) (isChar2 := isChar2)
    hψ.2.2.1 hd1 hd2 hd3 hg3 hg4
  have hsp_len : polySparsity (etAffPoly (R := F) isChar2 d₁ d₂ d₃ d₄ ψ hψ.2.2.1) =
      (etAffSparsePoly isChar2 d₁ d₂ d₃ d₄ ψ).terms.length := by
    rw [← toMvPolynomial_etAffSparsePoly (R := F) isChar2 d₁ d₂ d₃ d₄ ψ hψ.2.2.1]
    exact hcan.card_support_eq_length
  have hlen_flat_const : ∀ {α : Type} (l : List α) (f : α → List (ℤ × List (ℕ × ℕ))) (c : ℕ),
      (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
    intro α l f c hf
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, hf a (by simp),
        ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul, add_comm]
  constructor
  · intro hfalse
    subst hfalse
    rw [hsp_len, etAffSparsePoly]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
    have hq_len : ((List.range ψ.numVars).flatMap fun i =>
        [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])] ++
        mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
          (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃) ++
        mulLeftExpsTerms [(0, (3 * i + 3) * (d₂ + 1))]
          (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) d₃)).length =
        ψ.numVars * (2 * d₃ + 3) := by
      have := hlen_flat_const (List.range ψ.numVars)
        (fun i =>
          [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])] ++
          mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
            (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃) ++
          mulLeftExpsTerms [(0, (3 * i + 3) * (d₂ + 1))]
            (binomTwoVarTerms true (2 * i + 1) (2 * i + 2) d₃))
        (2 * d₃ + 3) (fun i _ => by
          simp only [List.length_append, List.length_singleton, length_mulLeftExpsTerms,
            length_binomTwoVarTerms]
          omega)
      simpa [List.length_range] using this
    have hr_len : (ψ.clauses.zipIdx.flatMap fun ck =>
        mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
          (prodTerms (etAffLitTerms false d₄ ck.1.l1)
            (prodTerms (etAffLitTerms false d₄ ck.1.l2)
              (etAffLitTerms false d₄ ck.1.l3)))).length =
        ψ.clauses.length * (d₄ + 1) ^ 3 := by
      have := hlen_flat_const ψ.clauses.zipIdx
        (fun ck =>
          mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
            (prodTerms (etAffLitTerms false d₄ ck.1.l1)
              (prodTerms (etAffLitTerms false d₄ ck.1.l2)
                (etAffLitTerms false d₄ ck.1.l3))))
        ((d₄ + 1) ^ 3) (fun ck _ => by
          simp only [length_mulLeftExpsTerms, length_prodTerms, etAffLitTerms, Bool.false_eq_true,
            ↓reduceIte, length_binomTwoVarTerms]
          ring)
      simpa [List.length_zipIdx] using this
    rw [hq_len, hr_len]
  · intro htrue
    subst htrue
    rw [hsp_len, etAffSparsePoly]
    simp only [↓reduceIte, List.length_append, List.length_singleton]
    have hq_len : ((List.range ψ.numVars).flatMap fun i =>
        [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])] ++
        mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
          (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃) ++
        [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (d₂ + 1)), (2 * i + 1, d₃)])]).length =
        ψ.numVars * (d₃ + 3) := by
      have := hlen_flat_const (List.range ψ.numVars)
        (fun i =>
          [((1 : ℤ), cleanExps [(0, (3 * i + 1) * (d₂ + 1)), (2 * i + 2, d₂)])] ++
          mulLeftExpsTerms [(0, (3 * i + 2) * (d₂ + 1))]
            (binomTwoVarTerms false (2 * i + 1) (2 * i + 2) d₃) ++
          [((1 : ℤ), cleanExps [(0, (3 * i + 3) * (d₂ + 1)), (2 * i + 1, d₃)])])
        (d₃ + 3) (fun i _ => by
          simp only [List.length_append, List.length_singleton, length_mulLeftExpsTerms,
            length_binomTwoVarTerms]
          omega)
      simpa [List.length_range] using this
    rw [hq_len]
    obtain ⟨c₀, rest, hcl_eq, hc₀_all⟩ := hψ.2.2.2.2
    have hlit_le : ∀ lit : ℕ × Bool, (etAffLitTerms true d₄ lit).length ≤ d₄ + 1 := by
      intro lit; unfold etAffLitTerms; split_ifs <;> simp [length_binomTwoVarTerms]
    have hlit_true : ∀ lit : ℕ × Bool, lit.2 = true →
      (etAffLitTerms true d₄ lit).length = d₄ + 1 := by
      intro lit hl; unfold etAffLitTerms; simp [hl, length_binomTwoVarTerms]
    have hr_lo : (d₄ + 1) ^ 3 ≤
        (ψ.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
            (prodTerms (etAffLitTerms true d₄ ck.1.l1)
              (prodTerms (etAffLitTerms true d₄ ck.1.l2)
                (etAffLitTerms true d₄ ck.1.l3)))).length := by
      rw [hcl_eq, List.zipIdx_cons, List.flatMap_cons, List.length_append]
      have hc0 : (mulLeftExpsTerms [(0, (0 + 1) * (3 * d₄ + 1))]
          (prodTerms (etAffLitTerms true d₄ c₀.l1)
            (prodTerms (etAffLitTerms true d₄ c₀.l2)
              (etAffLitTerms true d₄ c₀.l3)))).length = (d₄ + 1) ^ 3 := by
        rw [length_mulLeftExpsTerms, length_prodTerms, length_prodTerms, hlit_true c₀.l1 hc₀_all.1,
          hlit_true c₀.l2 hc₀_all.2.1, hlit_true c₀.l3 hc₀_all.2.2]
        ring
      exact hc0 ▸ Nat.le_add_right _ _
    have hr_hi :
        (ψ.clauses.zipIdx.flatMap fun ck =>
          mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
            (prodTerms (etAffLitTerms true d₄ ck.1.l1)
              (prodTerms (etAffLitTerms true d₄ ck.1.l2)
                (etAffLitTerms true d₄ ck.1.l3)))).length ≤
        ψ.clauses.length * (d₄ + 1) ^ 3 := by
      have hgen : ∀ l : List (Norm3Clause × ℕ),
          (l.flatMap fun ck =>
            mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
              (prodTerms (etAffLitTerms true d₄ ck.1.l1)
                (prodTerms (etAffLitTerms true d₄ ck.1.l2)
                  (etAffLitTerms true d₄ ck.1.l3)))).length ≤
          l.length * (d₄ + 1) ^ 3 := by
        intro l
        induction l with
        | nil => simp
        | cons ck cks ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul cks.length]
          have hck : (mulLeftExpsTerms [(0, (ck.2 + 1) * (3 * d₄ + 1))]
              (prodTerms (etAffLitTerms true d₄ ck.1.l1)
                (prodTerms (etAffLitTerms true d₄ ck.1.l2)
                  (etAffLitTerms true d₄ ck.1.l3)))).length ≤ (d₄ + 1) ^ 3 := by
            rw [length_mulLeftExpsTerms, length_prodTerms, length_prodTerms]
            have h1 := hlit_le ck.1.l1
            have h2 := hlit_le ck.1.l2
            have h3 := hlit_le ck.1.l3
            calc _ ≤ (d₄ + 1) * ((d₄ + 1) * (d₄ + 1)) :=
                  Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
              _ = (d₄ + 1) ^ 3 := by ring
          exact (Nat.add_le_add hck ih).trans (by rw [add_comm])
      simpa [List.length_zipIdx] using hgen ψ.clauses.zipIdx
    omega

/-- Unconditional non-degenerate witness for `theorem_etSparse_npHard_nonHomog`: over `ℚ`, `ZMod 3`,
and `ZMod 2`, the reduction maps a satisfiable exact-3-CNF inside `ETsparseSet` (with canonical
sparse representation) and an invalid/unsatisfiable CNF outside `ETsparseSet`. -/
theorem witness_etSparse_nonHomog :
    etAffReduction (ringChar ℚ) [[(0, true), (1, true), (2, true)]] ∈
      ETsparseSet ℚ (Int.cast : ℤ → ℚ) ∧
    (etAffReduction (ringChar ℚ) [[(0, true), (1, true), (2, true)]]).1.IsCanonicalSparseRep
      ℚ (Int.cast : ℤ → ℚ) ∧
    etAffReduction (ringChar ℚ) [[(0, true)]] ∉ ETsparseSet ℚ (Int.cast : ℤ → ℚ) ∧
    etAffReduction (ringChar (ZMod 2)) [[(0, true), (1, true), (2, true)]] ∈
      ETsparseSet (ZMod 2) (Int.cast : ℤ → ZMod 2) := by
  have hsat : ([[(0, true), (1, true), (2, true)]] : CNF ℕ) ∈ EUThreeSAT := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_singleton.1 hc with rfl
      rw [Clause.isExactThreeDistinct_iff]
      exact ⟨(0, true), (1, true), (2, true), rfl, by decide, by decide, by decide⟩
    · refine ⟨fun _ => true, ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_singleton.1 hc with rfl
      rw [Clause.eval_eq_true_iff]
      exact ⟨(0, true), by simp, rfl⟩
  have hunsat : ([[(0, true)]] : CNF ℕ) ∉ EUThreeSAT := by
    intro h
    have hc := h.1 [(0, true)] (by simp)
    rw [Clause.isExactThreeDistinct_iff] at hc
    rcases hc with ⟨a, b, d, heq, _⟩
    cases heq
  have hiff : ∀ (F : Type) [Field F] (φ : CNF ℕ),
      etAffReduction (ringChar F) φ ∈ ETsparseSet F (Int.cast : ℤ → F) ↔ φ ∈ EUThreeSAT := by
    intro F _ φ
    dsimp only [etAffReduction]
    set p := ringChar F
    set ψ := normalize3CNF 1 φ
    have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
    have hchar : if decide (p = 2) then (2 : F) = 0 else (2 : F) ≠ 0 := by
      by_cases hp2 : p = 2
      · simp only [hp2, decide_true, ↓reduceIte]
        have hcp : CharP F 2 := hp2 ▸ ringChar.charP F
        exact CharP.cast_eq_zero F 2
      · simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
        intro h2
        have hdvd : p ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
        rcases CharP.char_is_prime_or_zero F p with hp | hp0
        · exact hp2 ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hp.ne_one)
        · rw [hp0] at hdvd; norm_num at hdvd
    rw [← normalize3CNF_satisfiable_iff 1 φ, mem_ETsparseSet_iff, sparseOrbitComplexity_le_iff,
      toMvPolynomial_etAffSparsePoly _ _ _ _ _ ψ hwf.2.2.1]
    constructor
    · rintro ⟨A, b, hA, hle⟩
      exact etAff_bwd_satisfiable hwf hchar (le_roundToGoodDeg p _) (le_roundToGoodDeg p _)
        (le_roundToGoodDeg p _) (le_roundToGoodDeg p _)
        (goodBinomDeg_roundToGoodDeg F _) (goodBinomDeg_roundToGoodDeg F _)
        (goodBinomDeg_roundToGoodDeg F _) (goodBinomDeg_roundToGoodDeg F _) hA hle
    · rintro ⟨u, hu⟩
      refine ⟨etFwdMatrix (decide (p = 2)) u, 0, ?_,
        etAff_fwd_sparsity_le hwf.2.2.1 hwf.1 hchar (le_roundToGoodDeg p _) (le_roundToGoodDeg p _)
          (le_roundToGoodDeg p _) (goodBinomDeg_roundToGoodDeg F _)
          (goodBinomDeg_roundToGoodDeg F _) hu⟩
      change IsUnit (etFwdMatrix (F := F) (decide (p = 2)) u).det
      rw [etFwdMatrix_det]; exact isUnit_one
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(hiff ℚ _).2 hsat, ?_, fun h => hunsat ((hiff ℚ _).1 h), (hiff (ZMod 2) _).2 hsat⟩
  dsimp only [etAffReduction]
  exact isCanonicalSparseRep_etAffSparsePoly (F := ℚ)
    (normalize3CNF_wellFormed 1 _).2.2.1 (le_roundToGoodDeg _ _) (le_roundToGoodDeg _ _)
    (le_roundToGoodDeg _ _) (goodBinomDeg_roundToGoodDeg ℚ _) (goodBinomDeg_roundToGoodDeg ℚ _)

end ConstructiveReduction

end Papers.arxiv_2410_12251
