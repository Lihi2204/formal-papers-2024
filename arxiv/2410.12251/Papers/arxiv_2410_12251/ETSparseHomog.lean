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

public import Papers.arxiv_2410_12251.ETSparseHomogRep
public import Papers.arxiv_2410_12251.ETSparseNonHomog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# NP-hardness of Homogeneous $\mathrm{ETsparse}$ (Theorem 1(2))

This module completes the homogeneous reduction of Baraskar–Dewan–Saha–Sinha
(`ETSparse_NPhard.tex` §3.4, §3.5.3–3.5.4, and `Appendix.tex` §C.11) using `ETSparseHomogCore` and
`ETSparseHomogRep`:

- Reverse-direction satisfiability extraction (`etHom_bwd_satisfiable`, Propositions 3.4 & 3.8).
- Polynomial-time pivot-degree selection (`etHomPivotDegs`, `homPivotBound_etHomPivotDegs`),
  reduction (`etHomReduction`), **Theorem 1(2)** (`theorem_etSparse_npHard_homog`,
  `theorem_etSparse_npHard_homog_direct`) over every field, and an unconditional non-degenerate
  witness (`witness_etSparse_homog`).
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

section ReverseDirection

variable {F : Type*} [Field F]

/-- **Reverse direction for homogeneous $\mathrm{ETsparse}$ (Propositions 3.4 & 3.8)**: if
`affineSubst A b (etHomPoly ...)` has sparsity `≤ s₀`, then `ψ` is satisfiable. -/
theorem etHom_bwd_satisfiable {isChar2 : Bool} {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1)
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hpivot : HomPivotBound F (etTargetS ψ.numVars ψ.clauses.length d₄ d₅ + 1)
      ((3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)) d₁ d₂)
    (hd3 : 2 * d₄ ≤ d₃)
    (hd4 : ψ.clauses.length * (d₅ + 1) ^ 2 + 1 ≤ d₄)
    (hd5 : ψ.clauses.length ≤ d₅)
    (hg3 : GoodBinomDeg F d₃) (hg4 : GoodBinomDeg F d₄) (hg5 : GoodBinomDeg F d₅)
    {A : Matrix (Fin (2 * ψ.numVars + 2)) (Fin (2 * ψ.numVars + 2)) F} (hA : IsUnit A.det)
    {b : Fin (2 * ψ.numVars + 2) → F}
    (hle : polySparsity (affineSubst A b (etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1)) ≤
      etTargetS ψ.numVars ψ.clauses.length d₄ d₅) :
    ψ.Satisfiable := by
  classical
  have hn : 1 ≤ ψ.numVars := hψ.1
  have hd4_le : d₄ ≤ d₃ := by omega
  have hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃ := by
    intro hm0
    have hm1 : 1 ≤ ψ.clauses.length := Nat.pos_of_ne_zero hm0
    have h1 : (d₅ + 1) ^ 2 ≤ ψ.clauses.length * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm1
    have h2 : 2 * d₅ + 1 ≤ (d₅ + 1) ^ 2 := by nlinarith
    omega
  -- Reduce affine substitution to homogeneous linear substitution via Observation 2.1.
  have hhom := etHomPoly_isHomogeneous (R := F) isChar2 (d₁ := d₁) (d₂ := d₂) hψ.2.2.1
    hd4_le hd5_le
  have hle_lin : polySparsity (linearSubst A (etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ.2.2.1)) ≤
      etTargetS ψ.numVars ψ.clauses.length d₄ d₅ :=
    (polySparsity_linearSubst_le_affineSubst_of_isHomogeneous hhom A b).trans hle
  -- Step 1: `A(x₀) = C c₀ * X v₀` and `A(y₀) = C c₁ * X v₁` with `v₀ ≠ v₁`.
  have hxy0_triv : ¬ (2 ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) ∨
      2 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)))) := by
    intro hnt
    have hbig := etHom_x0_y0_fixed_or_large_sparsity (isChar2 := isChar2) hψ.2.2.1 hd4_le hd5_le
      hpivot hA hnt
    omega
  rw [not_or] at hxy0_triv
  have hli := linearIndependent_linearSubst_X hA
  have hℓx0_sp1 : polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) = 1 := by
    have h1 : 1 ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hli.ne_zero (homIdxX0 ψ.numVars)))
    omega
  have hℓy0_sp1 : polySparsity (linearSubst A (X (homIdxY0 ψ.numVars))) = 1 := by
    have h1 : 1 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars))) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hli.ne_zero (homIdxY0 ψ.numVars)))
    omega
  obtain ⟨v₀, c₀, hc₀, hx0⟩ :=
    (isLinearForm_linearSubst_X A (homIdxX0 ψ.numVars)).eq_C_mul_X_of_polySparsity_eq_one hℓx0_sp1
  obtain ⟨v₁, c₁, hc₁, hy0⟩ :=
    (isLinearForm_linearSubst_X A (homIdxY0 ψ.numVars)).eq_C_mul_X_of_polySparsity_eq_one hℓy0_sp1
  have hv01 : v₀ ≠ v₁ := by
    intro heq; subst heq
    have hdep : c₁ • linearSubst A (X (homIdxX0 ψ.numVars)) +
        (-c₀) • linearSubst A (X (homIdxY0 ψ.numVars)) = 0 := by
      rw [hx0, hy0]; simp only [Algebra.smul_def, algebraMap_eq, map_neg]; ring
    have hzero := (Fintype.linearIndependent_iff.1 hli)
      (fun j => if j = homIdxX0 ψ.numVars then c₁ else if j = homIdxY0 ψ.numVars then -c₀ else 0)
      (by
        rw [← Finset.sum_subset
          (Finset.subset_univ ({homIdxX0 ψ.numVars, homIdxY0 ψ.numVars} : Finset _))]
        · rw [Finset.sum_pair (homIdxX0_ne_homIdxY0 ψ.numVars)]
          simpa [homIdxX0_ne_homIdxY0, (homIdxX0_ne_homIdxY0 ψ.numVars).symm] using hdep
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]) (homIdxX0 ψ.numVars)
    simp [hc₁] at hzero
  -- Step 2: Variable-degree separation splits `polySparsity (f(Az))`.
  have hsum := etHom_sparsity_sum_of_x0_y0_fixed (isChar2 := isChar2) (d₁ := d₁) (d₂ := d₂)
    hψ.2.2.1 hd4_le hd5_le hv01 hc₀ hc₁ hx0 hy0
  rw [hsum] at hle_lin
  -- Step 3: For every `i`, `S(Q_i(Az)) < 2 d₄ + 3`, extracting `(v i, w i, α i, β i, u i)`.
  have hqi_all := fun i : Fin ψ.numVars =>
    etHom_qi_sparsity_analysis (isChar2 := isChar2) (m := ψ.clauses.length) (d₁ := d₁) (d₂ := d₂)
      hchar hd3 hg3 hg4 hA hc₀ hc₁ hx0 hy0 i
  have hqi_lt : ∀ i : Fin ψ.numVars,
      polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
      polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
      polySparsity (linearSubst A (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) <
        2 * d₄ + 3 := by
    intro j
    by_contra hge
    push Not at hge
    have hsumQ_ge : ψ.numVars * (d₄ + 3) + d₄ ≤
        ∑ i : Fin ψ.numVars,
          (polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
           polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
           polySparsity (linearSubst A
             (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i))) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin ψ.numVars =>
          polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
          polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
          polySparsity (linearSubst A
            (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)))
        (Finset.mem_univ j)
      have hrest : (ψ.numVars - 1) * (d₄ + 3) ≤
          ∑ i ∈ Finset.univ.erase j,
            (polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
             polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
             polySparsity (linearSubst A
               (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i))) := by
        calc (ψ.numVars - 1) * (d₄ + 3)
            = ∑ _i ∈ Finset.univ.erase j, (d₄ + 3) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun i _ => (hqi_all i).1
      have hmul : (ψ.numVars - 1) * (d₄ + 3) + (2 * d₄ + 3) = ψ.numVars * (d₄ + 3) + d₄ := by
        cases hnv : ψ.numVars with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; ring
      omega
    rw [etTargetS_eq] at hle_lin
    omega
  have hex : ∀ i : Fin ψ.numVars,
      ∃ t : (Fin (2 * ψ.numVars + 2) × Fin (2 * ψ.numVars + 2)) × (F × F) × Bool,
      t.2.1.1 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧
      linearSubst A (X (homIdxX ψ.numVars i)) = C t.2.1.1 * X t.1.1 ∧
      linearSubst A (X (homIdxY ψ.numVars i)) =
        C t.2.1.2 * X t.1.2 +
          C (if isChar2 then (if t.2.2 then (0 : F) else 1) else (if t.2.2 then -1 else 1)) *
            (C t.2.1.1 * X t.1.1) := by
    intro i
    obtain ⟨v, w, α, β, ui, hα, hβ, hx, hy⟩ := (hqi_all i).2 (hqi_lt i)
    exact ⟨((v, w), (α, β), ui), hα, hβ, hx, hy⟩
  choose t ht using hex
  let v : Fin ψ.numVars → Fin (2 * ψ.numVars + 2) := fun i => (t i).1.1
  let w : Fin ψ.numVars → Fin (2 * ψ.numVars + 2) := fun i => (t i).1.2
  let α : Fin ψ.numVars → F := fun i => (t i).2.1.1
  let β : Fin ψ.numVars → F := fun i => (t i).2.1.2
  let u : Fin ψ.numVars → Bool := fun i => (t i).2.2
  have hdist := pairwise_distinct_of_linearSubst_homTriangular hA (v₀ := v₀) (v₁ := v₁)
    (v := v) (w := w)
    (by rw [hx0, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (by rw [hy0, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.1, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.2, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w]))) ?_
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v]))))
  obtain ⟨hvw_ne, hv_inj, hw_inj⟩ := hdist
  -- Step 4: `u` satisfies every clause of `ψ`.
  refine ⟨u, ?_⟩
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  by_contra hunsat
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
      polySparsity (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)) = d₅ + 1 ∧
      (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)).vars ⊆ {w j, v j} := by
    intro j a hua
    have hact : linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j a) =
        C (β j) * X (w j) +
          C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
               else (if u j then -1 else 1) + (if a then -1 else 1))) * α j) * X (v j) := by
      have hAx := (ht j).2.2.1
      have hAy := (ht j).2.2.2
      rw [etHomLitForm_eq]
      dsimp only [v, w, α, β, u]
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, map_add, map_mul, hAx, hAy]
        have ha_eq : (if a = true then (-1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) else 1) =
            C (if a = true then (-1 : F) else 1) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]
        ring
      · simp only [h2, ↓reduceIte, map_add, map_mul, hAx, hAy]
        have ha_eq : (if a = true then (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) else 0) =
            C (if a = true then (1 : F) else 0) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]
        ring
    have hγ : ((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
        else (if u j then -1 else 1) + (if a then -1 else 1)) * α j) ≠ 0 := by
      refine mul_ne_zero ?_ (ht j).1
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
    have hβj : β j ≠ 0 := (ht j).2.1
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
        have hdisj : Disjoint (C (β j) * X (w j) : MvPolynomial (Fin (2 * ψ.numVars + 2)) F).support
            (C (((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
                 else (if u j then -1 else 1) +
                   (if a then -1 else 1))) * α j) * X (v j)).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
            MvPolynomial.support_monomial]
          simp only [hβj, hγ, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin (2 * ψ.numVars + 2) →₀ ℕ => f (w j)) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_wv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_eq_card_support, polySparsity_eq_card_support,
          MvPolynomial.support_monomial, MvPolynomial.support_monomial]
        simp only [hβj, hγ, ↓reduceIte, Finset.card_singleton]
      exact polySparsity_linearForm_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp2) hg5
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
      (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₅)).vars
      (linearSubst A
        (etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₅)).vars := by
    refine Disjoint.mono h1.2 h2.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm, hw_inj.ne hj12, hv_inj.ne hj12]
  have hdisj12_3 : Disjoint
      (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₅) *
        linearSubst A
          (etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₅)).vars
      (linearSubst A
        (etHomLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k]'hk).l3.2 ^ d₅)).vars := by
    refine Disjoint.mono
      ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union h1.2 h2.2)) h3.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm,
      hw_inj.ne hj13, hv_inj.ne hj13, hw_inj.ne hj23, hv_inj.ne hj23]
  have hRk_sp : polySparsity (linearSubst A
      (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k (ψ.clauses[k]'hk) hwf)) =
      (d₅ + 1) ^ 3 := by
    rw [etHomR_eq, map_mul, map_mul, map_pow, map_pow, hx0, hy0, mul_pow, mul_pow,
      ← map_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
      MvPolynomial.monomial_mul_monomial,
      polySparsity_monomial_mul _ (mul_ne_zero (pow_ne_zero _ hc₀) (pow_ne_zero _ hc₁)),
      map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12, h1.1, h2.1, h3.1]
    ring
  have hsumQ_ge : ψ.numVars * (d₄ + 3) ≤
      ∑ i : Fin ψ.numVars,
        (polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
         polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
         polySparsity (linearSubst A
           (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i))) := by
    calc ψ.numVars * (d₄ + 3) = ∑ _i : Fin ψ.numVars, (d₄ + 3) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hqi_all i).1
  have hsumR_ge : (d₅ + 1) ^ 3 ≤
      ∑ l : Fin ψ.clauses.length,
        polySparsity (linearSubst A
          (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ l.1 (ψ.clauses[l.1]'l.2)
            (hψ.2.2.1 _ (List.getElem_mem l.2)))) := by
    have hle_single := Finset.single_le_sum
      (f := fun l : Fin ψ.clauses.length =>
        polySparsity (linearSubst A
          (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ l.1 (ψ.clauses[l.1]'l.2)
            (hψ.2.2.1 _ (List.getElem_mem l.2)))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))
    exact hRk_sp.ge.trans hle_single
  rw [etTargetS_eq] at hle_lin
  have hmlt : ψ.clauses.length * (d₅ + 1) ^ 2 < (d₅ + 1) ^ 3 := by
    calc ψ.clauses.length * (d₅ + 1) ^ 2
        ≤ d₅ * (d₅ + 1) ^ 2 := Nat.mul_le_mul_right _ hd5
      _ < (d₅ + 1) * (d₅ + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d₅) (by positivity)
      _ = (d₅ + 1) ^ 3 := by ring
  omega

end ReverseDirection

/-! ### Pivot degree selection and Theorem 1(2) -/

section Theorem1Part2

/-- Constructive pivot degrees `(d₁, d₂)` for homogeneous $\mathrm{ETsparse}$ and
$\mathrm{Gap\text{-}ETsparse}$: `(B, B)` in characteristic `0`, and
`(p^{k₃}(p^{k₁}-1), p^{k₂}(p^{k₁}-1))` in positive characteristic `p ≥ 2`. -/
def etHomPivotDegs (p B D : ℕ) : ℕ × ℕ :=
  if 2 ≤ p then
    let pk1 := p ^ Nat.clog p (B + 1)
    let pk2 := p ^ Nat.clog p (D + 1)
    let d₂ := pk2 * (pk1 - 1)
    let pk3 := p ^ Nat.clog p (d₂ + D + 1)
    (pk3 * (pk1 - 1), d₂)
  else
    (B, B)

theorem homPivotBound_etHomPivotDegs (F : Type*) [Field F] (B D : ℕ) :
    HomPivotBound F B D (etHomPivotDegs (ringChar F) B D).1
      (etHomPivotDegs (ringChar F) B D).2 := by
  unfold etHomPivotDegs
  rw [homPivotBound_iff]
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · have h2 : 2 ≤ ringChar F := hp.two_le
    simp only [h2, ↓reduceIte]
    refine Or.inr ⟨ringChar F, ringChar.charP F, hp,
      Nat.clog (ringChar F) (B + 1),
      Nat.clog (ringChar F) (D + 1),
      Nat.clog (ringChar F) (ringChar F ^ Nat.clog (ringChar F) (D + 1) *
        (ringChar F ^ Nat.clog (ringChar F) (B + 1) - 1) + D + 1),
      ?_, ?_, ?_, rfl, rfl⟩
    · have := Nat.le_pow_clog hp.one_lt (B + 1); omega
    · have := Nat.le_pow_clog hp.one_lt (D + 1); omega
    · have := Nat.le_pow_clog hp.one_lt
        (ringChar F ^ Nat.clog (ringChar F) (D + 1) *
          (ringChar F ^ Nat.clog (ringChar F) (B + 1) - 1) + D + 1)
      omega
  · simp only [h0, show ¬ (2 ≤ 0) by decide, ↓reduceIte]
    have : CharP F 0 := by simpa [h0] using ringChar.charP F
    exact Or.inl ⟨CharP.charP_to_charZero F, by omega, by omega⟩

@[fun_prop]
theorem computableInPolyTime_etHomPivotDegs (p : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ => etHomPivotDegs p x.1 x.2)
      (encPair encUnary encUnary) (encPair encUnary encUnary) := by
  unfold etHomPivotDegs
  by_cases hp : 2 ≤ p
  · simp only [hp, ↓reduceIte]
    let encP := encPair encUnary encUnary
    have hpk1 : ComputableInPolyTime (fun x : ℕ × ℕ => p ^ Nat.clog p (x.1 + 1)) encP encUnary :=
      ComputableInPolyTime.unary_pow_clog_const (by fun_prop) p p
    have hpk2 : ComputableInPolyTime (fun x : ℕ × ℕ => p ^ Nat.clog p (x.2 + 1)) encP encUnary :=
      ComputableInPolyTime.unary_pow_clog_const (by fun_prop) p p
    have hpk1m : ComputableInPolyTime (fun x : ℕ × ℕ => p ^ Nat.clog p (x.1 + 1) - 1)
        encP encUnary :=
      ComputableInPolyTime.unary_sub' hpk1 (ComputableInPolyTime.const 1)
    have hd2 : ComputableInPolyTime
        (fun x : ℕ × ℕ => p ^ Nat.clog p (x.2 + 1) * (p ^ Nat.clog p (x.1 + 1) - 1))
        encP encUnary :=
      ComputableInPolyTime.unary_mul' hpk2 hpk1m
    have harg3 : ComputableInPolyTime
        (fun x : ℕ × ℕ =>
          p ^ Nat.clog p (x.2 + 1) * (p ^ Nat.clog p (x.1 + 1) - 1) + x.2 + 1) encP encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hd2 (by fun_prop))
        (ComputableInPolyTime.const 1)
    have hpk3 : ComputableInPolyTime
        (fun x : ℕ × ℕ =>
          p ^ Nat.clog p (p ^ Nat.clog p (x.2 + 1) * (p ^ Nat.clog p (x.1 + 1) - 1) + x.2 + 1))
        encP encUnary :=
      ComputableInPolyTime.unary_pow_clog_const harg3 p p
    have hd1 : ComputableInPolyTime
        (fun x : ℕ × ℕ =>
          p ^ Nat.clog p (p ^ Nat.clog p (x.2 + 1) * (p ^ Nat.clog p (x.1 + 1) - 1) + x.2 + 1) *
            (p ^ Nat.clog p (x.1 + 1) - 1)) encP encUnary :=
      ComputableInPolyTime.unary_mul' hpk3 hpk1m
    exact ComputableInPolyTime.pair hd1 hd2
  · simp only [hp, ↓reduceIte]; fun_prop

private def etHomBase (p : ℕ) (φ : CNF ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) :=
  let ψ := normalize3CNF 1 φ
  let m := ψ.clauses.length
  let d₅ := roundToGoodDeg p m
  let d₄ := roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)
  let d₃ := roundToGoodDeg p (2 * d₄)
  let s₀ := etTargetS ψ.numVars m d₄ d₅
  (((d₃, d₄), (d₅, s₀)), ψ)

private def etHomWithPiv (p : ℕ) (t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) :
    (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) :=
  let D := (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)
  (etHomPivotDegs p (t.1.2.2 + 1) D, t)

private def etHomFromPiv (isChar2 : Bool)
    (u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF)) :
    SparsePoly ℤ × ℕ :=
  (etHomSparsePoly isChar2 u.1.1 u.1.2 u.2.1.1.1 u.2.1.1.2 u.2.1.2.1 u.2.2, u.2.1.2.2)

/-- Polynomial-time reduction from `CNF ℕ` (`EUThreeSAT`) to `HomogeneousETsparseSet F Int.cast`
for any fixed field characteristic `p = ringChar F` (`ETSparse_NPhard.tex` §3.4 & §3.5.3–3.5.4). -/
def etHomReduction (p : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  etHomFromPiv (decide (p = 2)) (etHomWithPiv p (etHomBase p φ))

private theorem computableInPolyTime_etHomBase (p : ℕ) :
    ComputableInPolyTime (etHomBase p) encCNF
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF) := by
  unfold etHomBase
  simp only [etTargetS_eq]
  have hψ : ComputableInPolyTime (normalize3CNF 1) encCNF encNorm3CNF :=
    computableInPolyTime_normalize3CNF 1
  have hn : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).numVars) encCNF encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).clauses.length) encCNF encUnary := by
    fun_prop
  have hd5 : ComputableInPolyTime (fun φ => roundToGoodDeg p (normalize3CNF 1 φ).clauses.length)
      encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp hm
  have hsq5 : ComputableInPolyTime
      (fun φ => (roundToGoodDeg p (normalize3CNF 1 φ).clauses.length + 1) ^ 2)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp
      (ComputableInPolyTime.unary_add' hd5 (ComputableInPolyTime.const 1))
  have hd4 : ComputableInPolyTime
      (fun φ =>
        let m := (normalize3CNF 1 φ).clauses.length
        let d₅ := roundToGoodDeg p m
        roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hsq5)
        (ComputableInPolyTime.const 1))
  have hd3 : ComputableInPolyTime
      (fun φ =>
        let m := (normalize3CNF 1 φ).clauses.length
        let d₅ := roundToGoodDeg p m
        let d₄ := roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)
        roundToGoodDeg p (2 * d₄)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd4)
  have hs0 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let m := ψ.clauses.length
        let d₅ := roundToGoodDeg p m
        let d₄ := roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)
        1 + ψ.numVars * (d₄ + 3) + m * (d₅ + 1) ^ 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add' hd4 (ComputableInPolyTime.const 3))))
      (ComputableInPolyTime.unary_mul' hm hsq5)
  have h34 : ComputableInPolyTime _ encCNF (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair hd3 hd4
  have h5s : ComputableInPolyTime _ encCNF (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair hd5 hs0
  have hall : ComputableInPolyTime _ encCNF
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.pair h34 h5s
  exact ComputableInPolyTime.pair hall hψ

private theorem computableInPolyTime_etHomWithPiv (p : ℕ) :
    ComputableInPolyTime (etHomWithPiv p)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF))
          := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF
  have h1 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.1)
      encIn (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hd3 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.1.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
  have hs0 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.1.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h1)
  have hn : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.2.numVars)
      encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.2.clauses.length)
      encIn encUnary := by fun_prop
  have hD : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)) encIn encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn) hm)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 1))
  have harg : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (t.1.2.2 + 1, (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)))
      encIn (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair
      (ComputableInPolyTime.unary_add' hs0 (ComputableInPolyTime.const 1)) hD
  have hid : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t) encIn encIn := by fun_prop
  have hres : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (((fun x : ℕ × ℕ => etHomPivotDegs p x.1 x.2) ∘
          (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
            (t.1.2.2 + 1, (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)))) t,
          t))
      encIn (encPair (encPair encUnary encUnary) encIn) :=
    ComputableInPolyTime.pair
      ((computableInPolyTime_etHomPivotDegs p).comp harg) hid
  have heq : (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
      (((fun x : ℕ × ℕ => etHomPivotDegs p x.1 x.2) ∘
        (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
          (t.1.2.2 + 1, (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)))) t,
        t)) = etHomWithPiv p := by
    funext t
    simp only [etHomWithPiv, Function.comp_apply]
  exact heq ▸ hres

private theorem computableInPolyTime_etHomFromPiv (isChar2 : Bool) :
    ComputableInPolyTime (etHomFromPiv isChar2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF))
      (encPolyNatUnary ℤ encIntBin) := by
  unfold etHomFromPiv
  let encBase :=
    encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF
  let encU := encPair (encPair encUnary encUnary) encBase
  have hpiv : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.1)
      encU (encPair encUnary encUnary) := ComputableInPolyTime.fst _ _
  have hbase : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2)
      encU encBase := ComputableInPolyTime.snd _ _
  have h1 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1)
      encU (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp hbase
  have h34 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.1)
      encU (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst _ _).comp h1
  have h5s : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.2)
      encU (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd _ _).comp h1
  have hd5 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.2.1)
      encU encUnary := (ComputableInPolyTime.fst _ _).comp h5s
  have hs0 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.2.2)
      encU encUnary := (ComputableInPolyTime.snd _ _).comp h5s
  have hψ : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.2)
      encU encNorm3CNF := (ComputableInPolyTime.snd _ _).comp hbase
  have h1234 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => (u.1, u.2.1.1))
      encU (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.pair hpiv h34
  have h12345 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => ((u.1, u.2.1.1), u.2.1.2.1))
      encU (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary) :=
    ComputableInPolyTime.pair h1234 hd5
  have hpoly : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) =>
        etHomSparsePoly isChar2 u.1.1 u.1.2 u.2.1.1.1 u.2.1.1.2 u.2.1.2.1 u.2.2)
      encU (encSparsePolyUnary ℤ encIntBin) :=
    (computableInPolyTime_etHomSparsePoly isChar2).comp (ComputableInPolyTime.pair h12345 hψ)
  exact ComputableInPolyTime.pair hpoly (ComputableInPolyTime.unary_to_binary.comp hs0)

@[fun_prop]
theorem computableInPolyTime_etHomReduction (p : ℕ) :
    ComputableInPolyTime (etHomReduction p) encCNF (encPolyNatUnary ℤ encIntBin) :=
  (computableInPolyTime_etHomFromPiv (decide (p = 2))).comp
    ((computableInPolyTime_etHomWithPiv p).comp (computableInPolyTime_etHomBase p))

/-- **Theorem 1(2) (`Results.tex:7-9`, `Theorem: ETSparse NP-hard`)**: for any field `F`, there is
a deterministic polynomial-time many-one reduction from `ThreeSAT` (and `EUThreeSAT`) to
`HomogeneousETsparseSet F Int.cast`, so homogeneous $\mathrm{ETsparse}$ is NP-hard over every
field `F`. -/
theorem theorem_etSparse_npHard_homog (F : Type*) [Field F] :
    PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      ThreeSAT (HomogeneousETsparseSet F (Int.cast : ℤ → F)) ∧
    NPHard (encPolyNatUnary ℤ encIntBin) (HomogeneousETsparseSet F (Int.cast : ℤ → F)) := by
  have hred : PolyTimeReducible encCNF (encPolyNatUnary ℤ encIntBin)
      EUThreeSAT (HomogeneousETsparseSet F (Int.cast : ℤ → F)) := by
    refine ⟨etHomReduction (ringChar F), computableInPolyTime_etHomReduction (ringChar F), ?_⟩
    intro φ
    dsimp only [etHomReduction, etHomFromPiv, etHomWithPiv, etHomBase]
    set p := ringChar F
    set ψ := normalize3CNF 1 φ
    have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
    have hclauses : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars := hwf.2.2.1
    set n := ψ.numVars
    set m := ψ.clauses.length
    set d₅ := roundToGoodDeg p m
    set d₄ := roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)
    set d₃ := roundToGoodDeg p (2 * d₄)
    set s₀ := etTargetS n m d₄ d₅
    set D := (3 * n + m + 1) * (d₃ + 1)
    set piv := etHomPivotDegs p (s₀ + 1) D
    have hd5 : m ≤ d₅ := le_roundToGoodDeg p m
    have hd4 : m * (d₅ + 1) ^ 2 + 1 ≤ d₄ := le_roundToGoodDeg p _
    have hd3 : 2 * d₄ ≤ d₃ := le_roundToGoodDeg p _
    have hd4_le : d₄ ≤ d₃ := by omega
    have hd5_le : m ≠ 0 → 3 * d₅ ≤ d₃ := by
      intro hm0
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have h1 : (d₅ + 1) ^ 2 ≤ m * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm1
      have h2 : 2 * d₅ + 1 ≤ (d₅ + 1) ^ 2 := by nlinarith
      omega
    have hg3 : GoodBinomDeg F d₃ := goodBinomDeg_roundToGoodDeg F _
    have hg4 : GoodBinomDeg F d₄ := goodBinomDeg_roundToGoodDeg F _
    have hg5 : GoodBinomDeg F d₅ := goodBinomDeg_roundToGoodDeg F _
    have hpiv_bd := homPivotBound_etHomPivotDegs F (s₀ + 1) D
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
    rw [← normalize3CNF_satisfiable_iff 1 φ, mem_HomogeneousETsparseSet_iff, mem_ETsparseSet_iff]
    dsimp only
    rw [toMvPolynomial_etHomSparsePoly _ piv.1 piv.2 d₃ d₄ d₅ ψ hclauses]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨_, etHomPoly_isHomogeneous (decide (p = 2)) hclauses hd4_le hd5_le⟩, ?_⟩
      change sparseOrbitComplexity (etHomPoly (R :=
        F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ hclauses) ≤ s₀
      rw [sparseOrbitComplexity_le_iff]
      refine ⟨etHomFwdMatrix (decide (p = 2)) u, 0, ?_, ?_⟩
      · change IsUnit (etHomFwdMatrix (F := F) (decide (p = 2)) u).det
        rw [etHomFwdMatrix_det]; exact isUnit_one
      · rw [affineSubst_zero_eq_linearSubst]
        exact etHom_fwd_sparsity_le hclauses hchar hd4_le hd5_le hg4 hg5 hu
    · rintro ⟨_, hle⟩
      change sparseOrbitComplexity (etHomPoly (R :=
        F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ hclauses) ≤ s₀ at hle
      rw [sparseOrbitComplexity_le_iff] at hle
      rcases hle with ⟨A, b, hA, hle⟩
      exact etHom_bwd_satisfiable hwf hchar hpiv_bd hd3 hd4 hd5 hg3 hg4 hg5 hA hle
  exact ⟨polyTimeReducible_ThreeSAT_of_EUThreeSAT hred, npHard_of_polyTimeReducible_EUThreeSAT hred⟩

/-- **Theorem 1(2) for direct ring encodings**: if `(F, encF)` is a field whose `Int.cast` is
polynomial-time computable, then `HomogeneousETsparseSet F id` is NP-hard under
`encPolyNatUnary F encF`. -/
theorem theorem_etSparse_npHard_homog_direct (F : Type) {encF : F ↪ List Bool} [Field F]
    (hcast : ComputableInPolyTime (Int.cast : ℤ → F) encIntBin encF) :
    PolyTimeReducible encCNF (encPolyNatUnary F encF)
      ThreeSAT (HomogeneousETsparseSet F id) ∧
    NPHard (encPolyNatUnary F encF) (HomogeneousETsparseSet F id) := by
  have h := theorem_etSparse_npHard_homog F
  have hlift := polyTimeReducible_HomogeneousETsparseSet_direct hcast
  exact ⟨h.1.trans hlift, h.2.trans hlift⟩

/-- Unconditional non-degenerate witness for `theorem_etSparse_npHard_homog`: over `ℚ` and
`ZMod 2`, the homogeneous reduction maps a satisfiable exact-3-CNF into `HomogeneousETsparseSet`
(with canonical sparse representation) and an invalid CNF outside it. -/
theorem witness_etSparse_homog :
    etHomReduction (ringChar ℚ) [[(0, true), (1, true), (2, true)]] ∈
      HomogeneousETsparseSet ℚ (Int.cast : ℤ → ℚ) ∧
    (etHomReduction (ringChar ℚ) [[(0, true), (1, true), (2, true)]]).1.IsCanonicalSparseRep
      ℚ (Int.cast : ℤ → ℚ) ∧
    etHomReduction (ringChar ℚ) [[(0, true)]] ∉
      HomogeneousETsparseSet ℚ (Int.cast : ℤ → ℚ) ∧
    etHomReduction (ringChar (ZMod 2)) [[(0, true), (1, true), (2, true)]] ∈
      HomogeneousETsparseSet (ZMod 2) (Int.cast : ℤ → ZMod 2) := by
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
      etHomReduction (ringChar F) φ ∈ HomogeneousETsparseSet F (Int.cast : ℤ → F) ↔
        φ ∈ EUThreeSAT := by
    intro F _ φ
    dsimp only [etHomReduction, etHomFromPiv, etHomWithPiv, etHomBase]
    set p := ringChar F
    set ψ := normalize3CNF 1 φ
    have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
    have hclauses : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars := hwf.2.2.1
    set d₅ := roundToGoodDeg p ψ.clauses.length
    set d₄ := roundToGoodDeg p (ψ.clauses.length * (d₅ + 1) ^ 2 + 1)
    set d₃ := roundToGoodDeg p (2 * d₄)
    have hd5 : ψ.clauses.length ≤ d₅ := le_roundToGoodDeg p _
    have hd4 : ψ.clauses.length * (d₅ + 1) ^ 2 + 1 ≤ d₄ := le_roundToGoodDeg p _
    have hd3 : 2 * d₄ ≤ d₃ := le_roundToGoodDeg p _
    have hd4_le : d₄ ≤ d₃ := by omega
    have hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃ := by
      intro hm0
      have hm1 : 1 ≤ ψ.clauses.length := Nat.pos_of_ne_zero hm0
      have h1 : (d₅ + 1) ^ 2 ≤ ψ.clauses.length * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm1
      have h2 : 2 * d₅ + 1 ≤ (d₅ + 1) ^ 2 := by nlinarith
      omega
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
    rw [← normalize3CNF_satisfiable_iff 1 φ, mem_HomogeneousETsparseSet_iff, mem_ETsparseSet_iff]
    dsimp only
    rw [toMvPolynomial_etHomSparsePoly _ _ _ d₃ d₄ d₅ ψ hclauses]
    constructor
    · rintro ⟨_, hle⟩
      change sparseOrbitComplexity (etHomPoly (R :=
        F) (decide (p = 2)) _ _ d₃ d₄ d₅ ψ hclauses) ≤ _ at hle
      rw [sparseOrbitComplexity_le_iff] at hle
      rcases hle with ⟨A, b, hA, hle⟩
      exact etHom_bwd_satisfiable hwf hchar (homPivotBound_etHomPivotDegs F _ _) hd3 hd4 hd5
        (goodBinomDeg_roundToGoodDeg F _) (goodBinomDeg_roundToGoodDeg F _)
        (goodBinomDeg_roundToGoodDeg F _) hA hle
    · rintro ⟨u, hu⟩
      refine ⟨⟨_, etHomPoly_isHomogeneous (decide (p = 2)) hclauses hd4_le hd5_le⟩, ?_⟩
      change sparseOrbitComplexity (etHomPoly (R := F) (decide (p = 2)) _ _ d₃ d₄ d₅ ψ hclauses) ≤ _
      rw [sparseOrbitComplexity_le_iff]
      refine ⟨etHomFwdMatrix (decide (p = 2)) u, 0, ?_, ?_⟩
      · change IsUnit (etHomFwdMatrix (F := F) (decide (p = 2)) u).det
        rw [etHomFwdMatrix_det]; exact isUnit_one
      · rw [affineSubst_zero_eq_linearSubst]
        exact etHom_fwd_sparsity_le hclauses hchar hd4_le hd5_le
          (goodBinomDeg_roundToGoodDeg F _) (goodBinomDeg_roundToGoodDeg F _) hu
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(hiff ℚ _).2 hsat, ?_, fun h => hunsat ((hiff ℚ _).1 h), (hiff (ZMod 2) _).2 hsat⟩
  dsimp only [etHomReduction, etHomFromPiv, etHomWithPiv, etHomBase]
  have hwf := normalize3CNF_wellFormed 1 [[(0, true), (1, true), (2, true)]]
  exact isCanonicalSparseRep_etHomSparsePoly (F := ℚ) hwf.2.2.1
    (goodBinomDeg_roundToGoodDeg ℚ _) (goodBinomDeg_roundToGoodDeg ℚ _)

end Theorem1Part2

end Papers.arxiv_2410_12251
