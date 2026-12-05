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

public import Papers.arxiv_2410_12251.AlgebraHelpers
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic Core of $\mathrm{SETsparse}$ and $\mathrm{Gap\text{-}SETsparse}$ (Section 6 & Appendix
E)

This module formalizes the polynomial construction and algebraic analysis of Section 6
(`SparseShift.tex`) and Appendix E (`Appendix.tex`) over arbitrary integral domains `R`
(`[CommRing R] [IsDomain R]`, covering both `char R ≠ 2` and `char R = 2`):

- **Variable layout and polynomial**: `setIdxX0`, `setIdxX`, `setLitForm`, `setQ1`, `setQ2`,
  `setQ`, `setR`, `setPoly`, and `setTargetS`.
- **Pivot shift rigidity (`Lemma 6.1`)**: `set_x0_fixed_or_large_sparsity`.
- **Variable-degree separation (`Lemma 6.2`)**: `set_sparsity_sum_of_x0_fixed`.
- **Variable-gadget analysis (`Lemma 6.3` & sharp char-2 repair)**: `set_qi_sparsity_analysis`,
  `qi_shift_char2_sparsity`, and the public counterexample `counterexample_qi_shift_char2_literal`
  over `Polynomial (ZMod 2)` refuting the literal equality `S(Q_i(z + b)) = d₂ + 2` for arbitrary
  shifts over non-`𝔽₂` characteristic-2 integral domains (`SparseShift.tex:138-144`).
- **Forward, reverse, and gap bounds (`Propositions 6.1–6.4`, `Lemma 6.6`)**:
  `set_fwd_sparsity_le`, `set_bwd_satisfiable`, and `set_unsat_gap`.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial

/-! ### Variable indexing and polynomial definitions -/

section SetPolyDefs

/-- Index of the degree-separating pivot variable $x_0$ in `Fin (n + 1)`. -/
@[expose] def setIdxX0 (n : ℕ) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Index of the Boolean-variable coordinate $x_i$ ($i \in \mathrm{Fin}\, n$) in `Fin (n + 1)`. -/
@[expose] def setIdxX (n : ℕ) (i : Fin n) : Fin (n + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

theorem setIdxX0_val (n : ℕ) : (setIdxX0 n).1 = 0 := rfl

theorem setIdxX_val (n : ℕ) (i : Fin n) : (setIdxX n i).1 = i.1 + 1 := rfl

theorem setIdxX0_ne_setIdxX (n : ℕ) (i : Fin n) : setIdxX0 n ≠ setIdxX n i := by
  intro h; have := congrArg Fin.val h; simp [setIdxX0, setIdxX] at this

theorem setIdxX_injective (n : ℕ) : Function.Injective (setIdxX n) := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp only [setIdxX] at this; omega

variable {R : Type*} [CommRing R]

/-- Clause literal factor for $\mathrm{SETsparse}$: `X x_j + (-1)^{a}` when `isChar2 = false`,
and `X x_j + a` when `isChar2 = true`. -/
noncomputable def setLitForm (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    MvPolynomial (Fin (n + 1)) R :=
  X (setIdxX n j) +
    C (if isChar2 then (if a then (1 : R) else 0) else (if a then -1 else 1))

theorem setLitForm_eq (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    setLitForm (R := R) isChar2 n j a =
      X (setIdxX n j) +
        C (if isChar2 then (if a then (1 : R) else 0) else (if a then -1 else 1)) := by rfl

/-- First variable-gadget summand $Q_{i,1}$ (`SparseShift.tex:13, 111`). -/
noncomputable def setQ1 (isChar2 : Bool) (n d₂ : ℕ) (i : Fin n) : MvPolynomial (Fin (n + 1)) R :=
  X (setIdxX0 n) ^ ((2 * i.1 + 1) * (d₂ + 1)) *
    (if isChar2 then X (setIdxX n i) else X (setIdxX n i) + 1) ^ d₂

/-- Second variable-gadget summand $Q_{i,2}$ (`SparseShift.tex:14, 111`). -/
noncomputable def setQ2 (isChar2 : Bool) (n d₂ : ℕ) (i : Fin n) : MvPolynomial (Fin (n + 1)) R :=
  X (setIdxX0 n) ^ ((2 * i.1 + 2) * (d₂ + 1)) *
    (if isChar2 then X (setIdxX n i) + 1 else X (setIdxX n i) - 1) ^ d₂

/-- Combined variable gadget $Q_i = Q_{i,1} + Q_{i,2}$. -/
noncomputable def setQ (isChar2 : Bool) (n d₂ : ℕ) (i : Fin n) : MvPolynomial (Fin (n + 1)) R :=
  setQ1 isChar2 n d₂ i + setQ2 isChar2 n d₂ i

/-- Clause gadget $R_k = x_0^{k+1} \prod_{j \in C_k} \ell_{k,j}^{d_3}$
(`SparseShift.tex:17, 114`). -/
noncomputable def setR (isChar2 : Bool) (n d₃ k : ℕ) (c : Norm3Clause) (hc : c.WellFormed n) :
    MvPolynomial (Fin (n + 1)) R :=
  let j₁ : Fin n := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
  let j₂ : Fin n := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
  let j₃ : Fin n := ⟨c.l3.1, hc.2.2⟩
  X (setIdxX0 n) ^ (k + 1) *
    (setLitForm isChar2 n j₁ c.l1.2 ^ d₃ *
     setLitForm isChar2 n j₂ c.l2.2 ^ d₃ *
     setLitForm isChar2 n j₃ c.l3.2 ^ d₃)

/-- Full $\mathrm{SETsparse}$ reduction polynomial (`SparseShift.tex:27, 118`). -/
noncomputable def setPoly (isChar2 : Bool) (d₁ d₂ d₃ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) : MvPolynomial (Fin (ψ.numVars + 1)) R :=
  X (setIdxX0 ψ.numVars) ^ d₁ +
  (∑ i : Fin ψ.numVars, setQ isChar2 ψ.numVars d₂ i) +
  (∑ k : Fin ψ.clauses.length,
    setR isChar2 ψ.numVars d₃ k.1 (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))

/-- Target sparsity threshold $s_0 = 1 + n(d_2 + 2) + m(d_3 + 1)^2$ (`SparseShift.tex:19, 116`). -/
@[expose] def setTargetS (n m d₂ d₃ : ℕ) : ℕ :=
  1 + n * (d₂ + 2) + m * (d₃ + 1) ^ 2

theorem setTargetS_eq (n m d₂ d₃ : ℕ) :
    setTargetS n m d₂ d₃ = 1 + n * (d₂ + 2) + m * (d₃ + 1) ^ 2 := rfl

theorem setQ1_eq (isChar2 : Bool) (n d₂ : ℕ) (i : Fin n) :
    setQ1 (R := R) isChar2 n d₂ i =
      X (setIdxX0 n) ^ ((2 * i.1 + 1) * (d₂ + 1)) *
        (if isChar2 then X (setIdxX n i) else X (setIdxX n i) + 1) ^ d₂ := by rfl

theorem setQ2_eq (isChar2 : Bool) (n d₂ : ℕ) (i : Fin n) :
    setQ2 (R := R) isChar2 n d₂ i =
      X (setIdxX0 n) ^ ((2 * i.1 + 2) * (d₂ + 1)) *
        (if isChar2 then X (setIdxX n i) + 1 else X (setIdxX n i) - 1) ^ d₂ := by rfl

theorem setQ_eq (isChar2 : Bool) (n d₂ : ℕ) (i : Fin n) :
    setQ (R := R) isChar2 n d₂ i = setQ1 isChar2 n d₂ i + setQ2 isChar2 n d₂ i := by rfl

theorem setR_eq (isChar2 : Bool) (n d₃ k : ℕ) (c : Norm3Clause) (hc : c.WellFormed n) :
    setR (R := R) isChar2 n d₃ k c hc =
      X (setIdxX0 n) ^ (k + 1) *
        (setLitForm isChar2 n ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2 ^ d₃ *
         setLitForm isChar2 n ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2 ^ d₃ *
         setLitForm isChar2 n ⟨c.l3.1, hc.2.2⟩ c.l3.2 ^ d₃) := by rfl

theorem setPoly_eq (isChar2 : Bool) (d₁ d₂ d₃ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ =
      X (setIdxX0 ψ.numVars) ^ d₁ +
      (∑ i : Fin ψ.numVars, setQ isChar2 ψ.numVars d₂ i) +
      (∑ k : Fin ψ.clauses.length,
        setR isChar2 ψ.numVars d₃ k.1 (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2))) := by rfl

end SetPolyDefs

/-! ### Shift algebra helpers, Lemma 6.1, Lemma 6.2, Lemma 6.3, and char-2 counterexample -/

section SetAnalysis

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Shifting a polynomial that does not involve variable `v₀` produces a polynomial still avoiding
`v₀`. -/
private theorem not_mem_vars_shift {N : ℕ} (v₀ : Fin N) (b : Fin N → R)
    {g : MvPolynomial (Fin N) R} (hg : v₀ ∉ g.vars) :
    v₀ ∉ (shift b g).vars := by
  classical
  intro hmem
  rw [g.as_sum, map_sum] at hmem
  obtain ⟨m, hm_supp, hm_vars⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ hmem)
  have hm_v0 : v₀ ∉ m.support := fun hv =>
    hg ((MvPolynomial.mem_vars_iff_mem_support v₀).2 ⟨m, hm_supp, hv⟩)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, algebraMap_eq] at hm_vars
  rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hm_vars) with hC | hP
  · simp only [MvPolynomial.vars_C] at hC
    exact Finset.notMem_empty v₀ hC
  · rw [Finsupp.prod, map_prod] at hP
    have havoid : ∀ s : Finset (Fin N), v₀ ∉ s →
        v₀ ∉ (∏ j ∈ s, shift b ((X j : MvPolynomial (Fin N) R) ^ m j)).vars := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hv
        rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv) with h1 | h2
        · rw [map_pow, shift_X] at h1
          have hsub := MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ h1)
          simp only [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty,
            Finset.mem_singleton] at hsub
          exact hs (hsub ▸ Finset.mem_insert_self a s)
        · exact ih (fun h => hs (Finset.mem_insert_of_mem h)) h2
    exact havoid m.support hm_v0 hP

/-- Every monomial in `shift b (X v₀ ^ e * g)` (where `v₀ ∉ g.vars`) has `v₀`-degree `≤ e`. -/
private theorem varDeg_le_of_mem_support_shift_X_pow_mul {N : ℕ} (v₀ : Fin N) (b : Fin N → R)
    (e : ℕ) {g : MvPolynomial (Fin N) R} (hg : v₀ ∉ g.vars) {mon : Fin N →₀ ℕ}
    (hmon : mon ∈ (shift b (X v₀ ^ e * g)).support) : mon v₀ ≤ e := by
  classical
  rw [map_mul, map_pow, shift_X] at hmon
  have hmul := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hmon)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmul
  have hm₂_0 : m₂ v₀ = 0 := by
    by_contra hne
    exact not_mem_vars_shift v₀ b hg
      ((MvPolynomial.mem_vars_iff_mem_support v₀).2 ⟨m₂, hm₂, Finsupp.mem_support_iff.2 hne⟩)
  have hm₁_le : m₁ v₀ ≤ e := by
    have h1 := apply_le_totalDegree_of_mem_support hm₁ v₀
    have h2 := MvPolynomial.totalDegree_pow (X v₀ + C (b v₀) : MvPolynomial (Fin N) R) e
    have h3 : (X v₀ + C (b v₀) : MvPolynomial (Fin N) R).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one _) (by simp))
    nlinarith
  simp only [Finsupp.add_apply, hm₂_0, add_zero]
  exact hm₁_le

/-- When `b v₀ = 0` and `v₀ ∉ g.vars`, every monomial in `shift b (X v₀ ^ e * g)` has exact
`v₀`-degree equal to `e`. -/
private theorem varDeg_eq_of_mem_support_shift_X_pow_mul {N : ℕ} (v₀ : Fin N) {b : Fin N → R}
    (hb0 : b v₀ = 0) (e : ℕ) {g : MvPolynomial (Fin N) R} (hg : v₀ ∉ g.vars) {mon : Fin N →₀ ℕ}
    (hmon : mon ∈ (shift b (X v₀ ^ e * g)).support) : mon v₀ = e := by
  classical
  rw [map_mul, map_pow, shift_X, hb0, map_zero, add_zero, MvPolynomial.X_pow_eq_monomial] at hmon
  have hmul := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hmon)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmul
  have hm₁_eq : m₁ = Finsupp.single v₀ e :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm₁)
  subst hm₁_eq
  have hm₂_0 : m₂ v₀ = 0 := by
    by_contra hne
    exact not_mem_vars_shift v₀ b hg
      ((MvPolynomial.mem_vars_iff_mem_support v₀).2 ⟨m₂, hm₂, Finsupp.mem_support_iff.2 hne⟩)
  simp [Finsupp.add_apply, Finsupp.single_eq_same, hm₂_0]

private theorem not_mem_vars_setLitForm (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    setIdxX0 n ∉ (setLitForm (R := R) isChar2 n j a).vars := by
  classical
  intro hmem
  rw [setLitForm_eq] at hmem
  have hsub := MvPolynomial.vars_add_subset _ _ hmem
  simp only [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty,
    Finset.mem_singleton] at hsub
  exact setIdxX0_ne_setIdxX n j hsub

/-- **Lemma 6.1 & Lemma 6.6(1) (`SparseShift.tex:71-73, 184`)**: if `b x₀ ≠ 0`, `m < d₂ + 1`,
and `GoodBinomDeg R d₁`, then `d₁ - 2n(d₂ + 1) ≤ polySparsity (shift b (setPoly ...))`. -/
theorem set_x0_fixed_or_large_sparsity {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hm_lt : ψ.clauses.length < d₂ + 1)
    (hg1 : GoodBinomDeg R d₁)
    {b : Fin (ψ.numVars + 1) → R} (hb0 : b (setIdxX0 ψ.numVars) ≠ 0) :
    d₁ - 2 * ψ.numVars * (d₂ + 1) ≤
      polySparsity (shift b (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ)) := by
  classical
  let n := ψ.numVars
  let m := ψ.clauses.length
  let M := 2 * n * (d₂ + 1)
  let rest : MvPolynomial (Fin (n + 1)) R :=
    (∑ i : Fin n, setQ isChar2 n d₂ i) +
    (∑ k : Fin m, setR isChar2 n d₃ k.1 (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))
  have hrest_deg : ∀ mon ∈ (shift b rest).support, mon (setIdxX0 n) ≤ M := by
    intro mon hmon
    dsimp only [rest] at hmon
    rw [map_add, map_sum, map_sum] at hmon
    rcases Finset.mem_union.1 (MvPolynomial.support_add hmon) with hQ | hR
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hQ)
      rw [setQ_eq, map_add] at hi
      have hnot1 : setIdxX0 n ∉
          ((if isChar2 then (X (setIdxX n i) : MvPolynomial (Fin (n + 1)) R)
            else X (setIdxX n i) + 1) ^ d₂).vars := by
        intro hmem
        have hsub := MvPolynomial.vars_pow _ _ hmem
        split_ifs at hsub
        · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hsub
          exact setIdxX0_ne_setIdxX n i hsub
        · have h2 := MvPolynomial.vars_add_subset _ _ hsub
          simp only [MvPolynomial.vars_X, MvPolynomial.vars_one, Finset.union_empty,
            Finset.mem_singleton] at h2
          exact setIdxX0_ne_setIdxX n i h2
      have hnot2 : setIdxX0 n ∉
          ((if isChar2 then (X (setIdxX n i) + 1 : MvPolynomial (Fin (n + 1)) R)
            else X (setIdxX n i) - 1) ^ d₂).vars := by
        intro hmem
        have hsub := MvPolynomial.vars_pow _ _ hmem
        split_ifs at hsub
        · have h2 := MvPolynomial.vars_add_subset _ _ hsub
          simp only [MvPolynomial.vars_X, MvPolynomial.vars_one, Finset.union_empty,
            Finset.mem_singleton] at h2
          exact setIdxX0_ne_setIdxX n i h2
        · rw [sub_eq_add_neg] at hsub
          have h2 := MvPolynomial.vars_add_subset _ _ hsub
          simp only [MvPolynomial.vars_X, MvPolynomial.vars_neg, MvPolynomial.vars_one,
            Finset.union_empty, Finset.mem_singleton] at h2
          exact setIdxX0_ne_setIdxX n i h2
      rcases Finset.mem_union.1 (MvPolynomial.support_add hi) with h1 | h2
      · rw [setQ1_eq] at h1
        have hle := varDeg_le_of_mem_support_shift_X_pow_mul (setIdxX0 n) b _ hnot1 h1
        have hi2 : 2 * i.1 + 1 ≤ 2 * n := by omega
        calc mon (setIdxX0 n) ≤ (2 * i.1 + 1) * (d₂ + 1) := hle
          _ ≤ (2 * n) * (d₂ + 1) := Nat.mul_le_mul_right _ hi2
      · rw [setQ2_eq] at h2
        have hle := varDeg_le_of_mem_support_shift_X_pow_mul (setIdxX0 n) b _ hnot2 h2
        have hi2 : 2 * i.1 + 2 ≤ 2 * n := by omega
        calc mon (setIdxX0 n) ≤ (2 * i.1 + 2) * (d₂ + 1) := hle
          _ ≤ (2 * n) * (d₂ + 1) := Nat.mul_le_mul_right _ hi2
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hR)
      have hc := hψ _ (List.getElem_mem k.2)
      let j₁ : Fin n := ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
      let j₂ : Fin n := ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hc.2.1 hc.2.2⟩
      let j₃ : Fin n := ⟨(ψ.clauses[k.1]'k.2).l3.1, hc.2.2⟩
      rw [setR_eq] at hk
      have hnotR : setIdxX0 n ∉
          (setLitForm (R := R) isChar2 n j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₃ *
            setLitForm isChar2 n j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₃ *
            setLitForm isChar2 n j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₃).vars := by
        intro hmem
        rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hmem) with h12 | h3
        · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ h12) with h1 | h2
          · exact not_mem_vars_setLitForm isChar2 n j₁ _ (MvPolynomial.vars_pow _ _ h1)
          · exact not_mem_vars_setLitForm isChar2 n j₂ _ (MvPolynomial.vars_pow _ _ h2)
        · exact not_mem_vars_setLitForm isChar2 n j₃ _ (MvPolynomial.vars_pow _ _ h3)
      have hle := varDeg_le_of_mem_support_shift_X_pow_mul (setIdxX0 n) b (k.1 + 1) hnotR hk
      have hk_le : k.1 + 1 ≤ m := k.2
      have hM : m ≤ M := by
        by_cases hn0 : n = 0
        · exfalso; have hwf := hψ _ (List.getElem_mem k.2); have := hwf.2.2; omega
        · have : 1 ≤ 2 * n := by omega
          calc m ≤ d₂ + 1 := by omega
            _ = 1 * (d₂ + 1) := (one_mul _).symm
            _ ≤ (2 * n) * (d₂ + 1) := Nat.mul_le_mul_right _ this
      omega
  -- Every `r ∈ Finset.Ioc M d₁` yields a distinct monomial `Finsupp.single (setIdxX0 n) r` in
  -- `shift b (setPoly ...)` since `shift b (X x₀ ^ d₁)` has nonzero coeff and `shift b rest` has 0.
  let f := fun r : ℕ => Finsupp.single (setIdxX0 n) r
  have hsub : (Finset.Ioc M d₁).image f ⊆
      (shift b (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ)).support := by
    intro mon hmon
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hmon
    obtain ⟨hrM, hrd1⟩ := Finset.mem_Ioc.1 hr
    rw [MvPolynomial.mem_support_iff, setPoly_eq, add_assoc, map_add]
    change (shift b (X (setIdxX0 n) ^ d₁) + shift b rest).coeff (f r) ≠ 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hrest0 : (shift b rest).coeff (f r) = 0 := by
      by_contra hne
      have hbd := hrest_deg (f r) (MvPolynomial.mem_support_iff.2 hne)
      simp only [f, Finsupp.single_eq_same] at hbd
      omega
    rw [hrest0, add_zero, map_pow, shift_X, add_pow, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single r]
    · rw [← map_pow, ← map_natCast C, mul_assoc, ← map_mul, MvPolynomial.X_pow_eq_monomial,
        mul_comm (monomial _ 1), MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      simp only [f, ↓reduceIte]
      exact mul_ne_zero (pow_ne_zero _ hb0) (natCast_choose_ne_zero_of_goodBinomDeg hg1 hrd1)
    · intro j _ hjr
      rw [← map_pow, ← map_natCast C, mul_assoc, ← map_mul, MvPolynomial.X_pow_eq_monomial,
        mul_comm (monomial _ 1), MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (setIdxX0 n) j ≠ f r := fun h => by
        have := congrArg (fun u : Fin (n + 1) →₀ ℕ => u (setIdxX0 n)) h
        simp only [f, Finsupp.single_eq_same] at this; exact hjr this
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  have hinj : Set.InjOn f ↑(Finset.Ioc M d₁) := by
    intro r₁ _ r₂ _ h
    have := congrArg (fun u : Fin (n + 1) →₀ ℕ => u (setIdxX0 n)) h
    simpa [f, Finsupp.single_eq_same] using this
  have hcard : d₁ - M = ((Finset.Ioc M d₁).image f).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc]
  rw [polySparsity_eq_card_support, hcard]
  exact Finset.card_le_card hsub

/-- **Lemma 6.2 (`SparseShift.tex:74-78`)**: when `b x₀ = 0`, `m < d₂ + 1`, and
`2n(d₂ + 1) < d₁`, all summands of `shift b (setPoly ...)` are degree-separated in `x₀`, so their
sparsities add up exactly. -/
theorem set_sparsity_sum_of_x0_fixed {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hm_lt : ψ.clauses.length < d₂ + 1)
    (hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁)
    {b : Fin (ψ.numVars + 1) → R} (hb0 : b (setIdxX0 ψ.numVars) = 0) :
    polySparsity (shift b (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ)) =
      1 +
      (∑ i : Fin ψ.numVars,
        (polySparsity (shift b (setQ1 (R := R) isChar2 ψ.numVars d₂ i)) +
         polySparsity (shift b (setQ2 (R := R) isChar2 ψ.numVars d₂ i)))) +
      (∑ k : Fin ψ.clauses.length,
        polySparsity (shift b
          (setR (R := R) isChar2 ψ.numVars d₃ k.1 (ψ.clauses[k.1]'k.2)
            (hψ _ (List.getElem_mem k.2))))) := by
  classical
  let n := ψ.numVars
  let m := ψ.clauses.length
  have hq1_deg : ∀ (i : Fin n) (mon : Fin (n + 1) →₀ ℕ),
      mon ∈ (shift b (setQ1 (R := R) isChar2 n d₂ i)).support →
      mon (setIdxX0 n) = (2 * i.1 + 1) * (d₂ + 1) := by
    intro i mon hmon
    rw [setQ1_eq] at hmon
    refine varDeg_eq_of_mem_support_shift_X_pow_mul (setIdxX0 n) hb0 _ ?_ hmon
    intro hmem
    have hsub := MvPolynomial.vars_pow _ _ hmem
    split_ifs at hsub
    · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hsub
      exact setIdxX0_ne_setIdxX n i hsub
    · have h2 := MvPolynomial.vars_add_subset _ _ hsub
      simp only [MvPolynomial.vars_X, MvPolynomial.vars_one, Finset.union_empty,
        Finset.mem_singleton] at h2
      exact setIdxX0_ne_setIdxX n i h2
  have hq2_deg : ∀ (i : Fin n) (mon : Fin (n + 1) →₀ ℕ),
      mon ∈ (shift b (setQ2 (R := R) isChar2 n d₂ i)).support →
      mon (setIdxX0 n) = (2 * i.1 + 2) * (d₂ + 1) := by
    intro i mon hmon
    rw [setQ2_eq] at hmon
    refine varDeg_eq_of_mem_support_shift_X_pow_mul (setIdxX0 n) hb0 _ ?_ hmon
    intro hmem
    have hsub := MvPolynomial.vars_pow _ _ hmem
    split_ifs at hsub
    · have h2 := MvPolynomial.vars_add_subset _ _ hsub
      simp only [MvPolynomial.vars_X, MvPolynomial.vars_one, Finset.union_empty,
        Finset.mem_singleton] at h2
      exact setIdxX0_ne_setIdxX n i h2
    · rw [sub_eq_add_neg] at hsub
      have h2 := MvPolynomial.vars_add_subset _ _ hsub
      simp only [MvPolynomial.vars_X, MvPolynomial.vars_neg, MvPolynomial.vars_one,
        Finset.union_empty, Finset.mem_singleton] at h2
      exact setIdxX0_ne_setIdxX n i h2
  have hr_deg : ∀ (k : Fin m) (mon : Fin (n + 1) →₀ ℕ),
      mon ∈ (shift b (setR (R := R) isChar2 n d₃ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).support →
      mon (setIdxX0 n) = k.1 + 1 := by
    intro k mon hmon
    have hc := hψ _ (List.getElem_mem k.2)
    let j₁ : Fin n := ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
    let j₂ : Fin n := ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hc.2.1 hc.2.2⟩
    let j₃ : Fin n := ⟨(ψ.clauses[k.1]'k.2).l3.1, hc.2.2⟩
    rw [setR_eq] at hmon
    refine varDeg_eq_of_mem_support_shift_X_pow_mul (setIdxX0 n) hb0 _ ?_ hmon
    intro hmem
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hmem) with h12 | h3
    · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact not_mem_vars_setLitForm isChar2 n j₁ _ (MvPolynomial.vars_pow _ _ h1)
      · exact not_mem_vars_setLitForm isChar2 n j₂ _ (MvPolynomial.vars_pow _ _ h2)
    · exact not_mem_vars_setLitForm isChar2 n j₃ _ (MvPolynomial.vars_pow _ _ h3)
  have hlead_eq : shift b (X (setIdxX0 n) ^ d₁ : MvPolynomial (Fin (n + 1)) R) =
      monomial (Finsupp.single (setIdxX0 n) d₁) 1 := by
    rw [map_pow, shift_X, hb0, map_zero, add_zero, MvPolynomial.X_pow_eq_monomial]
  have hlead_deg : ∀ mon ∈ (shift b (X (setIdxX0 n) ^ d₁ : MvPolynomial (Fin (n + 1)) R)).support,
      mon (setIdxX0 n) = d₁ := by
    intro mon hmon
    rw [hlead_eq] at hmon
    have hmeq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hmon)
    subst hmeq; simp [Finsupp.single_eq_same]
  have hlead_sp : polySparsity (shift b (X (setIdxX0 n) ^ d₁ : MvPolynomial (Fin (n + 1)) R)) =
    1 := by
    rw [hlead_eq, polySparsity_monomial_of_ne_zero _ one_ne_zero]
  have hqi_deg : ∀ (i : Fin n) (mon : Fin (n + 1) →₀ ℕ),
      mon ∈ (shift b (setQ (R := R) isChar2 n d₂ i)).support →
      (2 * i.1 + 1) * (d₂ + 1) ≤ mon (setIdxX0 n) ∧
      mon (setIdxX0 n) ≤ (2 * i.1 + 2) * (d₂ + 1) := by
    intro i mon hmon
    rw [setQ_eq, map_add] at hmon
    rcases Finset.mem_union.1 (MvPolynomial.support_add hmon) with h1 | h2
    · rw [hq1_deg i mon h1]; exact ⟨le_rfl, by nlinarith⟩
    · rw [hq2_deg i mon h2]; exact ⟨by nlinarith, le_rfl⟩
  have hqi_sp : ∀ i : Fin n,
      polySparsity (shift b (setQ (R := R) isChar2 n d₂ i)) =
        polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) +
        polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i)) := by
    intro i
    rw [setQ_eq, map_add]
    refine polySparsity_add_of_disjoint_support ?_
    rw [Finset.disjoint_left]
    intro mon h1 h2
    have := hq1_deg i mon h1; have := hq2_deg i mon h2; nlinarith
  have hQ_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => (shift b (setQ (R := R) isChar2 n d₂ i)).support) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro mon hi hj
    have := hqi_deg i mon hi; have := hqi_deg j mon hj
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hR_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun k : Fin m => (shift b (setR (R := R) isChar2 n d₃ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).support) := by
    intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro mon hk hl
    have := hr_deg k mon hk; have := hr_deg l mon hl
    exact hkl (Fin.ext (by omega))
  have hQ_all : ∀ mon ∈ (∑ i : Fin n, shift b (setQ (R := R) isChar2 n d₂ i)).support,
      d₂ + 1 ≤ mon (setIdxX0 n) ∧ mon (setIdxX0 n) ≤ 2 * n * (d₂ + 1) := by
    intro mon hmon
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmon)
    have h := hqi_deg i mon hi
    have h1 : 1 ≤ 2 * i.1 + 1 := by omega
    have h2 : 2 * i.1 + 2 ≤ 2 * n := by omega
    exact ⟨le_trans (by nlinarith) h.1, h.2.trans (by nlinarith)⟩
  have hR_all : ∀ mon ∈ (∑ k : Fin m, shift b (setR (R := R) isChar2 n d₃ k.1 (ψ.clauses[k.1]'k.2)
      (hψ _ (List.getElem_mem k.2)))).support, mon (setIdxX0 n) ≤ m := by
    intro mon hmon
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmon)
    have := hr_deg k mon hk; have := k.2; omega
  have hd1 : Disjoint (shift b (X (setIdxX0 n) ^ d₁ : MvPolynomial (Fin (n + 1)) R)).support
      (∑ i : Fin n, shift b (setQ (R := R) isChar2 n d₂ i)).support := by
    rw [Finset.disjoint_left]; intro mon h1 h2
    have := hlead_deg mon h1; have := hQ_all mon h2; dsimp only [n] at *; omega
  have hd2 : Disjoint
      (shift b (X (setIdxX0 n) ^ d₁ : MvPolynomial (Fin (n + 1)) R) +
        ∑ i : Fin n, shift b (setQ (R := R) isChar2 n d₂ i)).support
      (∑ k : Fin m, shift b (setR (R := R) isChar2 n d₃ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).support := by
    rw [Finset.disjoint_left]; intro mon h12 h3
    have hR := hR_all mon h3
    rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
    · have := hlead_deg mon h1
      obtain ⟨k, _, _⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum h3)
      have hwf := hψ _ (List.getElem_mem k.2)
      have hn1 : 1 ≤ ψ.numVars := by have := hwf.2.2; omega
      dsimp only [n, m] at *; nlinarith
    · have := hQ_all mon h2; dsimp only [n, m] at *; omega
  rw [setPoly_eq, map_add, map_add, map_sum, map_sum,
    polySparsity_add_of_disjoint_support hd2, polySparsity_add_of_disjoint_support hd1,
    hlead_sp, polySparsity_sum_of_pairwise_disjoint Finset.univ _ hQ_disj,
    polySparsity_sum_of_pairwise_disjoint Finset.univ _ hR_disj]
  congr 2
  exact Finset.sum_congr rfl fun i _ => hqi_sp i

/-- Sparsity of `(X v + C c) ^ d` over any integral domain under `GoodBinomDeg R d`: `1` if
`c = 0`, else `d + 1`. -/
theorem polySparsity_X_add_C_pow [DecidableEq R] {N : ℕ} (v : Fin N) (c : R) {d : ℕ}
    (hd : GoodBinomDeg R d) :
    polySparsity ((X v + C c : MvPolynomial (Fin N) R) ^ d) =
      if c = 0 then 1 else d + 1 := by
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, add_zero, ↓reduceIte, MvPolynomial.X_pow_eq_monomial,
      polySparsity_monomial_of_ne_zero _ one_ne_zero]
  · simp only [hc, ↓reduceIte]
    have h1 : (X v + C c : MvPolynomial (Fin N) R) = C 1 * X v + C c := by simp
    rw [h1]
    exact polySparsity_single_affine_pow v one_ne_zero hc hd

/-- **Lemma 6.3 (`SparseShift.tex:80-86`) & sharp char-2 repair (`SparseShift.tex:138-144`)**:
when `b x₀ = 0` and `GoodBinomDeg R d₂`, `S(Q_i(z + b)) ≥ d₂ + 2`, with equality iff
`b x_i ∈ {0, 1}` (char 2) or `b x_i ∈ {-1, 1}` (char `≠ 2`), and otherwise `= 2 d₂ + 2`. -/
theorem set_qi_sparsity_analysis {isChar2 : Bool} {n d₂ : ℕ} (hd₂ : 1 ≤ d₂)
    (hchar : if isChar2 then (2 : R) = 0 else (2 : R) ≠ 0)
    (hg2 : GoodBinomDeg R d₂)
    {b : Fin (n + 1) → R} (hb0 : b (setIdxX0 n) = 0) (i : Fin n) :
    d₂ + 2 ≤ polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i)) ∧
    (polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i)) = d₂ + 2 ↔
      (if isChar2 then b (setIdxX n i) = 0 ∨ b (setIdxX n i) = 1
       else b (setIdxX n i) = -1 ∨ b (setIdxX n i) = 1)) ∧
    (polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i)) ≠ d₂ + 2 →
      polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) +
        polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i)) = 2 * d₂ + 2) := by
  classical
  have hstrip : ∀ (e : ℕ) (g : MvPolynomial (Fin (n + 1)) R),
      polySparsity (shift b (X (setIdxX0 n) ^ e * g)) = polySparsity (shift b g) := by
    intro e g
    rw [map_mul, map_pow, shift_X, hb0, map_zero, add_zero, MvPolynomial.X_pow_eq_monomial]
    exact polySparsity_monomial_mul _ one_ne_zero _
  have hq1 : polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) =
      if (if isChar2 then b (setIdxX n i) else b (setIdxX n i) + 1) = 0 then 1 else d₂ + 1 := by
    rw [setQ1_eq, hstrip, map_pow]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_add, shift_X, map_one]
      rw [show (X (setIdxX n i) + C (b (setIdxX n i)) + 1 : MvPolynomial (Fin (n + 1)) R) =
        X (setIdxX n i) + C (b (setIdxX n i) + 1) by rw [map_add, map_one]; ring]
      exact polySparsity_X_add_C_pow _ _ hg2
    · simp only [↓reduceIte, shift_X]
      exact polySparsity_X_add_C_pow _ _ hg2
  have hq2 : polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i)) =
      if (if isChar2 then b (setIdxX n i) + 1 else b (setIdxX n i) - 1) = 0 then 1 else d₂ + 1 := by
    rw [setQ2_eq, hstrip, map_pow]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, shift_X, map_one]
      rw [show (X (setIdxX n i) + C (b (setIdxX n i)) - 1 : MvPolynomial (Fin (n + 1)) R) =
        X (setIdxX n i) + C (b (setIdxX n i) - 1) by rw [map_sub, map_one]; ring]
      exact polySparsity_X_add_C_pow _ _ hg2
    · simp only [↓reduceIte, map_add, shift_X, map_one]
      rw [show (X (setIdxX n i) + C (b (setIdxX n i)) + 1 : MvPolynomial (Fin (n + 1)) R) =
        X (setIdxX n i) + C (b (setIdxX n i) + 1) by rw [map_add, map_one]; ring]
      exact polySparsity_X_add_C_pow _ _ hg2
  let s := polySparsity (shift b (setQ1 (R := R) isChar2 n d₂ i)) +
    polySparsity (shift b (setQ2 (R := R) isChar2 n d₂ i))
  change d₂ + 2 ≤ s ∧
    (s = d₂ + 2 ↔
      (if isChar2 then b (setIdxX n i) = 0 ∨ b (setIdxX n i) = 1
       else b (setIdxX n i) = -1 ∨ b (setIdxX n i) = 1)) ∧
    (s ≠ d₂ + 2 → s = 2 * d₂ + 2)
  cases h2 : isChar2
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar hq1 hq2 ⊢
    by_cases h1 : b (setIdxX n i) + 1 = 0
    · have hneq : b (setIdxX n i) - 1 ≠ 0 := by
        intro h2z
        have : (2 : R) = (b (setIdxX n i) + 1) - (b (setIdxX n i) - 1) := by ring
        rw [h1, h2z, sub_self] at this; exact hchar this
      have hs : s = d₂ + 2 := by
        dsimp only [s]; rw [h2, hq1, hq2]; simp only [h1, hneq, ↓reduceIte]; omega
      have hbi : b (setIdxX n i) = -1 := eq_neg_of_add_eq_zero_left h1
      exact ⟨by omega, ⟨fun _ => Or.inl hbi, fun _ => hs⟩, fun h => absurd hs h⟩
    · by_cases h2z : b (setIdxX n i) - 1 = 0
      · have hs : s = d₂ + 2 := by
          dsimp only [s]; rw [h2, hq1, hq2]; simp only [h1, h2z, ↓reduceIte]
        have hbi : b (setIdxX n i) = 1 := sub_eq_zero.1 h2z
        exact ⟨by omega, ⟨fun _ => Or.inr hbi, fun _ => hs⟩, fun h => absurd hs h⟩
      · have hs : s = 2 * d₂ + 2 := by
          dsimp only [s]; rw [h2, hq1, hq2]; simp only [h1, h2z, ↓reduceIte]; omega
        refine ⟨by omega, ⟨fun heq => by omega, ?_⟩, fun _ => hs⟩
        rintro (h | h)
        · exfalso; exact h1 (by rw [h]; ring)
        · exfalso; exact h2z (by rw [h]; ring)
  · simp only [h2, ↓reduceIte] at hchar hq1 hq2 ⊢
    have h11 : (1 : R) + 1 = 0 := by simpa [one_add_one_eq_two] using hchar
    by_cases h1 : b (setIdxX n i) = 0
    · have hs : s = d₂ + 2 := by
        dsimp only [s]; rw [h2, hq1, hq2]
        simp only [h1, ↓reduceIte, zero_add, one_ne_zero]; omega
      exact ⟨by omega, ⟨fun _ => Or.inl h1, fun _ => hs⟩, fun h => absurd hs h⟩
    · by_cases h2z : b (setIdxX n i) + 1 = 0
      · have hs : s = d₂ + 2 := by
          dsimp only [s]; rw [h2, hq1, hq2]; simp only [h1, h2z, ↓reduceIte]
        have hbi : b (setIdxX n i) = 1 := by
          have : b (setIdxX n i) - 1 = (b (setIdxX n i) + 1) - (1 + 1) := by ring
          rw [h2z, h11, sub_self] at this; exact sub_eq_zero.1 this
        exact ⟨by omega, ⟨fun _ => Or.inr hbi, fun _ => hs⟩, fun h => absurd hs h⟩
      · have hs : s = 2 * d₂ + 2 := by
          dsimp only [s]; rw [h2, hq1, hq2]; simp only [h1, h2z, ↓reduceIte]; omega
        refine ⟨by omega, ⟨fun heq => by omega, ?_⟩, fun _ => hs⟩
        rintro (h | h)
        · exfalso; exact h1 h
        · exfalso; exact h2z (by rw [h]; exact h11)

/-- **Sharp repair of `SparseShift.tex:138-144` (`Lemma: Qi sparsity analysis: shift char 2`)**:
over any characteristic-2 integral domain `R` and any `1 ≤ d₂` with `GoodBinomDeg R d₂`,
`S(Q_i(z + b)) ≥ d₂ + 2`, with equality iff `b_{|x_i} ∈ {0, 1}`, and `2 d₂ + 2` otherwise. -/
theorem qi_shift_char2_sparsity {n d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hchar2 : (2 : R) = 0)
    (hg2 : GoodBinomDeg R d₂) {b : Fin (n + 1) → R} (hb0 : b (setIdxX0 n) = 0) (i : Fin n) :
    d₂ + 2 ≤ polySparsity (shift b (setQ1 (R := R) true n d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) true n d₂ i)) ∧
    (polySparsity (shift b (setQ1 (R := R) true n d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) true n d₂ i)) = d₂ + 2 ↔
      b (setIdxX n i) = 0 ∨ b (setIdxX n i) = 1) ∧
    (polySparsity (shift b (setQ1 (R := R) true n d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) true n d₂ i)) ≠ d₂ + 2 →
      polySparsity (shift b (setQ1 (R := R) true n d₂ i)) +
        polySparsity (shift b (setQ2 (R := R) true n d₂ i)) = 2 * d₂ + 2) := by
  have h := set_qi_sparsity_analysis (isChar2 := true) hd₂ (by simpa using hchar2) hg2 hb0 i
  simpa using h

/-- **Case-1 public counterexample to literal `SparseShift.tex:138-144`**:
over the characteristic-2 integral domain `R = Polynomial (ZMod 2)`, taking `n = 1`, `d₂ = 1`,
`b(x₀) = 0`, `b(x₁) = T` (`Polynomial.X ∉ {0, 1}`), `Q_1(z + b)` has sparsity `4 ≠ 3 = d₂ + 2`
(whereas `SparseShift.tex:138-144` literally states `S(Q_i(z + b)) = d₂ + 2` for all
`b ∈ F^{|z|}`). -/
theorem counterexample_qi_shift_char2_literal :
    let R := Polynomial (ZMod 2)
    let b : Fin 2 → R := fun v => if v = setIdxX0 1 then 0 else Polynomial.X
    CharP R 2 ∧
    polySparsity (shift b (setQ (R := R) true 1 1 ⟨0, by omega⟩)) = 4 ∧
    polySparsity (shift b (setQ (R := R) true 1 1 ⟨0, by omega⟩)) ≠ 1 + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  set R := Polynomial (ZMod 2)
  let b : Fin 2 → R := fun v => if v = setIdxX0 1 then 0 else Polynomial.X
  have hcp : CharP R 2 := by
    rw [charP_iff]
    intro k
    have hC : (k : R) = Polynomial.C (k : ZMod 2) := by simp
    rw [hC, Polynomial.C_eq_zero, ZMod.natCast_eq_zero_iff]
  have hb0 : b (setIdxX0 1) = 0 := by simp [b]
  have hb1 : b (setIdxX 1 ⟨0, by omega⟩) = Polynomial.X := by
    have hne : setIdxX 1 ⟨0, by omega⟩ ≠ setIdxX0 1 := by decide
    dsimp only [b]; simp only [hne, ↓reduceIte]
  have hX0 : (Polynomial.X : R) ≠ 0 := Polynomial.X_ne_zero
  have hX1 : (Polynomial.X : R) + 1 ≠ 0 := by
    intro h0
    have := congrArg (fun p : R => p.coeff 1) h0
    simp [Polynomial.coeff_one] at this
  have hdisj : Disjoint (shift b (setQ1 (R := R) true 1 1 ⟨0, by omega⟩)).support
      (shift b (setQ2 (R := R) true 1 1 ⟨0, by omega⟩)).support := by
    rw [Finset.disjoint_left]; intro mon h1 h2
    rw [setQ1_eq] at h1; rw [setQ2_eq] at h2
    have hd1 := varDeg_eq_of_mem_support_shift_X_pow_mul (setIdxX0 1) hb0 _ (by
      simp [setIdxX0_ne_setIdxX]) h1
    have hd2 := varDeg_eq_of_mem_support_shift_X_pow_mul (setIdxX0 1) hb0 _ (by
      intro hmem
      have := MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ hmem)
      simp only [MvPolynomial.vars_X, MvPolynomial.vars_one, Finset.union_empty,
        Finset.mem_singleton] at this
      exact setIdxX0_ne_setIdxX 1 ⟨0, by omega⟩ this) h2
    omega
  have hg1 : GoodBinomDeg R 1 := Or.inr ⟨2, hcp, Nat.prime_two, Or.inl (by omega)⟩
  have hsp1 : polySparsity (shift b (setQ1 (R := R) true 1 1 ⟨0, by omega⟩)) = 2 := by
    rw [setQ1_eq, map_mul, map_pow, shift_X, hb0, map_zero, add_zero,
      MvPolynomial.X_pow_eq_monomial, polySparsity_monomial_mul _ one_ne_zero]
    simp only [↓reduceIte, pow_one, shift_X, hb1]
    have := polySparsity_X_add_C_pow (R := R) (setIdxX 1 ⟨0, by omega⟩) (Polynomial.X : R) hg1
    simpa [hX0] using this
  have hsp2 : polySparsity (shift b (setQ2 (R := R) true 1 1 ⟨0, by omega⟩)) = 2 := by
    rw [setQ2_eq, map_mul, map_pow, shift_X, hb0, map_zero, add_zero,
      MvPolynomial.X_pow_eq_monomial, polySparsity_monomial_mul _ one_ne_zero]
    simp only [↓reduceIte, pow_one, map_add, shift_X, map_one, hb1]
    rw [show (X (setIdxX 1 ⟨0, by omega⟩) + C (Polynomial.X : R) + 1 :
        MvPolynomial (Fin 2) R) =
        X (setIdxX 1 ⟨0, by omega⟩) + C ((Polynomial.X : R) + 1) by rw [map_add, map_one]; ring]
    have := polySparsity_X_add_C_pow (R := R) (setIdxX 1 ⟨0, by omega⟩) ((Polynomial.X : R) + 1) hg1
    simpa [hX1] using this
  have hspQ : polySparsity (shift b (setQ (R := R) true 1 1 ⟨0, by omega⟩)) = 4 := by
    rw [setQ_eq, map_add, polySparsity_add_of_disjoint_support hdisj, hsp1, hsp2]
  exact ⟨hcp, hspQ, by rw [hspQ]; decide⟩

/-- **Forward direction (`Propositions 6.1 & 6.3`)**: if `u` satisfies `ψ`, then the Boolean shift
`b_u` satisfies `polySparsity (shift b_u (setPoly ...)) ≤ setTargetS n m d₂ d₃`. -/
theorem set_fwd_sparsity_le {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hchar : if isChar2 then (2 : R) = 0 else (2 : R) ≠ 0)
    (hm_lt : ψ.clauses.length < d₂ + 1)
    (hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁)
    (hg2 : GoodBinomDeg R d₂) (hg3 : GoodBinomDeg R d₃)
    {u : Fin ψ.numVars → Bool} (hu : ψ.eval u) :
    let b : Fin (ψ.numVars + 1) → R := fun v =>
      if h : v.1 = 0 then 0
      else
        let i : Fin ψ.numVars := ⟨v.1 - 1, by omega⟩
        if isChar2 then (if u i then 0 else 1) else (if u i then -1 else 1)
    polySparsity (shift b (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ)) ≤
      setTargetS ψ.numVars ψ.clauses.length d₂ d₃ := by
  classical
  dsimp only
  let b : Fin (ψ.numVars + 1) → R := fun v =>
    if h : v.1 = 0 then 0
    else
      let i : Fin ψ.numVars := ⟨v.1 - 1, by omega⟩
      if isChar2 then (if u i then 0 else 1) else (if u i then -1 else 1)
  have hb0 : b (setIdxX0 ψ.numVars) = 0 := by simp [b, setIdxX0]
  have hbi : ∀ i : Fin ψ.numVars,
      b (setIdxX ψ.numVars i) =
        if isChar2 then (if u i then 0 else 1) else (if u i then -1 else 1) := by
    intro i; simp [b, setIdxX]
  rw [set_sparsity_sum_of_x0_fixed hψ hm_lt hd1_gt hb0]
  have hQ_eq : ∀ i : Fin ψ.numVars,
      polySparsity (shift b (setQ1 (R := R) isChar2 ψ.numVars d₂ i)) +
      polySparsity (shift b (setQ2 (R := R) isChar2 ψ.numVars d₂ i)) = d₂ + 2 := by
    intro i
    by_cases hd0 : d₂ = 0
    · subst hd0
      rw [setQ1_eq, setQ2_eq, pow_zero, pow_zero, mul_one, mul_one, map_pow, map_pow, shift_X,
        hb0, map_zero, add_zero, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    · have h := (set_qi_sparsity_analysis (by omega : 1 ≤ d₂) hchar hg2 hb0 i).2.1
      rw [h, hbi i]
      cases isChar2 <;> cases u i <;> simp
  have hR_le : ∀ k : Fin ψ.clauses.length,
      polySparsity (shift b (setR (R := R) isChar2 ψ.numVars d₃ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))) ≤ (d₃ + 1) ^ 2 := by
    intro k
    let c := ψ.clauses[k.1]'k.2
    have hc : c.WellFormed ψ.numVars := hψ _ (List.getElem_mem k.2)
    let j₁ : Fin ψ.numVars := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨c.l3.1, hc.2.2⟩
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hc.1; omega
    have hj13 : j₁ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₃] at this
      have := hc.1; have := hc.2.1; omega
    have hj23 : j₂ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hc.2.1; omega
    have hlit_act : ∀ (j : Fin ψ.numVars) (a : Bool),
        shift b (setLitForm (R := R) isChar2 ψ.numVars j a) =
          X (setIdxX ψ.numVars j) +
            C ((if isChar2 then (if u j then (0 : R) else 1) + (if a then 1 else 0)
                else (if u j then -1 else 1) + (if a then -1 else 1))) := by
      intro j a
      rw [setLitForm_eq, map_add, shift_X, MvPolynomial.algHom_C, algebraMap_eq, hbi j,
        add_assoc, ← map_add]
      cases isChar2 <;> simp
    have hlit_vars : ∀ (j : Fin ψ.numVars) (a : Bool),
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)).vars ⊆
          {setIdxX ψ.numVars j} := by
      intro j a z hz
      rw [map_pow, hlit_act] at hz
      have hsub := MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ hz)
      simp only [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at hsub
      exact hsub
    have hlit_le : ∀ (j : Fin ψ.numVars) (a : Bool),
        polySparsity (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)) ≤ d₃ + 1 := by
      intro j a; rw [map_pow, hlit_act, polySparsity_X_add_C_pow _ _ hg3]
      split_ifs <;> omega
    have hlit_one : ∀ (j : Fin ψ.numVars) (a : Bool), u j ≠ a →
        polySparsity (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)) = 1 := by
      intro j a hne
      rw [map_pow, hlit_act, polySparsity_X_add_C_pow _ _ hg3]
      have h0 : (if isChar2 then (if u j then (0 : R) else 1) + (if a then 1 else 0)
          else (if u j then -1 else 1) + (if a then -1 else 1)) = 0 := by
        cases h2 : isChar2 <;> cases huj : u j <;> cases ha : a
        · exact absurd (huj.trans ha.symm) hne
        · simp
        · simp
        · exact absurd (huj.trans ha.symm) hne
        · exact absurd (huj.trans ha.symm) hne
        · simp only [h2, ↓reduceIte] at hchar; simpa [one_add_one_eq_two] using hchar
        · simp
        · exact absurd (huj.trans ha.symm) hne
      simp [h0]
    have hdisj12 : Disjoint
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₁ c.l1.2 ^ d₃)).vars
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₂ c.l2.2 ^ d₃)).vars :=
      Disjoint.mono (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2)
        (by simp [(setIdxX_injective ψ.numVars).ne hj12])
    have hdisj12_3 : Disjoint
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₁ c.l1.2 ^ d₃) *
          shift b (setLitForm (R := R) isChar2 ψ.numVars j₂ c.l2.2 ^ d₃)).vars
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₃ c.l3.2 ^ d₃)).vars :=
      Disjoint.mono ((MvPolynomial.vars_mul _ _).trans
        (Finset.union_subset_union (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2)))
        (hlit_vars j₃ c.l3.2)
        (by simp [Finset.disjoint_iff_ne, (setIdxX_injective ψ.numVars).ne hj13,
          (setIdxX_injective ψ.numVars).ne hj23])
    rw [setR_eq, map_mul, map_pow, shift_X, hb0, map_zero, add_zero,
      MvPolynomial.X_pow_eq_monomial, polySparsity_monomial_mul _ one_ne_zero,
      map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12]
    have hev := hu c (List.getElem_mem k.2)
    have h1 := hlit_le j₁ c.l1.2; have h2 := hlit_le j₂ c.l2.2; have h3 := hlit_le j₃ c.l3.2
    rcases hev with ⟨_, hsat⟩ | ⟨_, hsat⟩ | ⟨_, hsat⟩
    · rw [hlit_one j₁ c.l1.2 hsat, one_mul]; nlinarith
    · rw [hlit_one j₂ c.l2.2 hsat, mul_one]; nlinarith
    · rw [hlit_one j₃ c.l3.2 hsat, mul_one]; nlinarith
  have hsumQ : ∑ i : Fin ψ.numVars,
      (polySparsity (shift b (setQ1 (R := R) isChar2 ψ.numVars d₂ i)) +
       polySparsity (shift b (setQ2 (R := R) isChar2 ψ.numVars d₂ i))) = ψ.numVars * (d₂ + 2) := by
    simp [hQ_eq]
  have hsumR : ∑ k : Fin ψ.clauses.length,
      polySparsity (shift b (setR (R := R) isChar2 ψ.numVars d₃ k.1 (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))) ≤ ψ.clauses.length * (d₃ + 1) ^ 2 := by
    calc _ ≤ ∑ _k : Fin ψ.clauses.length, (d₃ + 1) ^ 2 := Finset.sum_le_sum fun k _ => hR_le k
      _ = ψ.clauses.length * (d₃ + 1) ^ 2 := by simp
  rw [hsumQ, setTargetS]; omega

/-- **Reverse direction (`Propositions 6.2 & 6.4`)**: if `polySparsity (shift b (setPoly ...)) ≤
setTargetS n m d₂ d₃`, then `ψ` is satisfiable. -/
theorem set_bwd_satisfiable {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1)
    (hchar : if isChar2 then (2 : R) = 0 else (2 : R) ≠ 0)
    (hd1 : 4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2 ≤ d₁)
    (hd2 : ψ.clauses.length * (d₃ + 1) ^ 2 + 1 ≤ d₂)
    (hd3 : ψ.clauses.length ≤ d₃)
    (hg1 : GoodBinomDeg R d₁) (hg2 : GoodBinomDeg R d₂) (hg3 : GoodBinomDeg R d₃)
    {b : Fin (ψ.numVars + 1) → R}
    (hle : polySparsity (shift b (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ.2.2.1)) ≤
      setTargetS ψ.numVars ψ.clauses.length d₂ d₃) :
    ψ.Satisfiable := by
  classical
  have hm_lt : ψ.clauses.length < d₂ + 1 := by
    have : ψ.clauses.length ≤ ψ.clauses.length * (d₃ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁ := by
    have : 2 * ψ.numVars * (d₂ + 1) ≤ 4 * ψ.numVars * (d₂ + 1) := by nlinarith
    omega
  have hb0 : b (setIdxX0 ψ.numVars) = 0 := by
    by_contra hne
    have hbig := set_x0_fixed_or_large_sparsity (R := R) (isChar2 := isChar2) (d₃ := d₃)
      hψ.2.2.1 hm_lt hg1 hne
    have h4 : 4 * ψ.numVars * (d₂ + 1) =
        2 * ψ.numVars * (d₂ + 1) + 2 * ψ.numVars * (d₂ + 1) := by ring
    have hnd : ψ.numVars * (d₂ + 2) ≤ 2 * ψ.numVars * (d₂ + 1) := by
      calc ψ.numVars * (d₂ + 2) ≤ ψ.numVars * (2 * (d₂ + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ψ.numVars * (d₂ + 1) := by ring
    rw [setTargetS] at hle; omega
  rw [set_sparsity_sum_of_x0_fixed hψ.2.2.1 hm_lt hd1_gt hb0] at hle
  have hqi_all := fun i : Fin ψ.numVars =>
    set_qi_sparsity_analysis (by omega : 1 ≤ d₂) hchar hg2 hb0 i
  -- Notice we do not even need `b x_i ∈ {±1}` for the clause step; defining `u i` directly works!
  let u : Fin ψ.numVars → Bool := fun i =>
    if isChar2 then decide (b (setIdxX ψ.numVars i) = 0)
    else decide (b (setIdxX ψ.numVars i) = -1)
  refine ⟨u, ?_⟩
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  by_contra hunsat
  have hwf := hψ.2.2.1 _ (List.getElem_mem hk)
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
      polySparsity (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)) = d₃ + 1 ∧
      (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)).vars ⊆ {setIdxX ψ.numVars j} := by
    intro j a hua
    have hact : shift b (setLitForm (R := R) isChar2 ψ.numVars j a) =
        X (setIdxX ψ.numVars j) +
          C (b (setIdxX ψ.numVars j) +
            (if isChar2 then (if a then (1 : R) else 0) else (if a then -1 else 1))) := by
      rw [setLitForm_eq, map_add, shift_X, MvPolynomial.algHom_C, algebraMap_eq, add_assoc,
        ← map_add]
    have hne0 : b (setIdxX ψ.numVars j) +
        (if isChar2 then (if a then (1 : R) else 0) else (if a then -1 else 1)) ≠ 0 := by
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : b (setIdxX ψ.numVars j) ≠ -1 :=
            of_decide_eq_false (by simpa [u, h2] using hua)
          intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
        · simp only [↓reduceIte]
          have heq : b (setIdxX ψ.numVars j) = -1 :=
            of_decide_eq_true (by simpa [u, h2] using hua)
          rw [heq]; have : (-1 : R) + -1 = -(2 : R) := by ring
          rw [this]; exact neg_ne_zero.2 hchar
      · simp only [↓reduceIte]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact of_decide_eq_false (by simpa [u, h2] using hua)
        · simp only [↓reduceIte]
          have heq : b (setIdxX ψ.numVars j) = 0 :=
            of_decide_eq_true (by simpa [u, h2] using hua)
          rw [heq, zero_add]; exact one_ne_zero
    rw [map_pow, hact]
    refine ⟨by rw [polySparsity_X_add_C_pow _ _ hg3]; simp [hne0], ?_⟩
    intro z hz
    have hsub := MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ hz)
    simp only [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at hsub
    exact hsub
  have hj12 : j₁ ≠ j₂ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hwf.1; omega
  have hj13 : j₁ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₃] at this
    have := hwf.1; have := hwf.2.1; omega
  have hj23 : j₂ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hwf.2.1; omega
  have h1 := hlit_sp j₁ _ hu1; have h2 := hlit_sp j₂ _ hu2; have h3 := hlit_sp j₃ _ hu3
  have hdisj12 : Disjoint
      (shift b (setLitForm (R := R) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₃)).vars
      (shift b (setLitForm (R := R) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₃)).vars :=
    Disjoint.mono h1.2 h2.2 (by simp [(setIdxX_injective ψ.numVars).ne hj12])
  have hdisj12_3 : Disjoint
      (shift b (setLitForm (R := R) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₃) *
        shift b (setLitForm (R := R) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₃)).vars
      (shift b (setLitForm (R := R) isChar2 ψ.numVars j₃ (ψ.clauses[k]'hk).l3.2 ^ d₃)).vars :=
    Disjoint.mono ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union h1.2 h2.2)) h3.2
      (by simp [Finset.disjoint_iff_ne, (setIdxX_injective ψ.numVars).ne hj13,
        (setIdxX_injective ψ.numVars).ne hj23])
  have hRk_sp : polySparsity (shift b
      (setR (R := R) isChar2 ψ.numVars d₃ k (ψ.clauses[k]'hk) hwf)) = (d₃ + 1) ^ 3 := by
    rw [setR_eq, map_mul, map_pow, shift_X, hb0, map_zero, add_zero,
      MvPolynomial.X_pow_eq_monomial, polySparsity_monomial_mul _ one_ne_zero,
      map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12, h1.1, h2.1, h3.1]; ring
  have hsumQ_ge : ψ.numVars * (d₂ + 2) ≤
      ∑ i : Fin ψ.numVars,
        (polySparsity (shift b (setQ1 (R := R) isChar2 ψ.numVars d₂ i)) +
         polySparsity (shift b (setQ2 (R := R) isChar2 ψ.numVars d₂ i))) := by
    calc ψ.numVars * (d₂ + 2) = ∑ _i : Fin ψ.numVars, (d₂ + 2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hqi_all i).1
  have hle_single := Finset.single_le_sum
    (f := fun l : Fin ψ.clauses.length =>
      polySparsity (shift b (setR (R := R) isChar2 ψ.numVars d₃ l.1 (ψ.clauses[l.1]'l.2)
        (hψ.2.2.1 _ (List.getElem_mem l.2)))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))
  have hsumR_ge : (d₃ + 1) ^ 3 ≤ _ := hRk_sp.ge.trans hle_single
  have hmlt : ψ.clauses.length * (d₃ + 1) ^ 2 < (d₃ + 1) ^ 3 := by
    calc ψ.clauses.length * (d₃ + 1) ^ 2
        ≤ d₃ * (d₃ + 1) ^ 2 := Nat.mul_le_mul_right _ hd3
      _ < (d₃ + 1) * (d₃ + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d₃) (by positivity)
      _ = (d₃ + 1) ^ 3 := by ring
  rw [setTargetS] at hle; omega

/-- **Lemma 6.6 (`SparseShift.tex:181-188`, `Lemma: unsat gap-shift`)**: when `ψ` is unsatisfiable
and `d₁, d₂, d₃` satisfy the gap inequalities, every shift `shift b (setPoly ...)` has sparsity
at least `(d₃ + 1) ^ 3`. -/
theorem set_unsat_gap {isChar2 : Bool} {d₁ d₂ d₃ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1) (hunsat : ¬ ψ.Satisfiable)
    (hchar : if isChar2 then (2 : R) = 0 else (2 : R) ≠ 0)
    (hd1 : d₂ ^ 2 + 4 * ψ.numVars * (d₂ + 1) + 2 * d₂ + 2 ≤ d₁)
    (hd2 : ψ.clauses.length * (d₃ + 1) ^ 2 + 1 ≤ d₂)
    (hg1 : GoodBinomDeg R d₁) (hg3 : GoodBinomDeg R d₃)
    (b : Fin (ψ.numVars + 1) → R) :
    (d₃ + 1) ^ 3 ≤ polySparsity (shift b (setPoly (R := R) isChar2 d₁ d₂ d₃ ψ hψ.2.2.1)) := by
  classical
  have hm : 1 ≤ ψ.clauses.length := hψ.2.1
  have hm_lt : ψ.clauses.length < d₂ + 1 := by
    have : ψ.clauses.length ≤ ψ.clauses.length * (d₃ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hd1_gt : 2 * ψ.numVars * (d₂ + 1) < d₁ := by
    have : 2 * ψ.numVars * (d₂ + 1) ≤ 4 * ψ.numVars * (d₂ + 1) := by nlinarith
    omega
  by_cases hb0 : b (setIdxX0 ψ.numVars) = 0
  · rw [set_sparsity_sum_of_x0_fixed hψ.2.2.1 hm_lt hd1_gt hb0]
    let u : Fin ψ.numVars → Bool := fun i =>
      if isChar2 then decide (b (setIdxX ψ.numVars i) = 0)
      else decide (b (setIdxX ψ.numVars i) = -1)
    have hnot_eval : ¬ ψ.eval u := fun hev => hunsat ⟨u, hev⟩
    rw [Norm3CNF.eval_iff] at hnot_eval; push Not at hnot_eval
    obtain ⟨c, hc_mem, hc_unsat⟩ := hnot_eval
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc_mem
    have hwf := hψ.2.2.1 _ (List.getElem_mem hk)
    let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l1.1, lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l2.1, lt_trans hwf.2.1 hwf.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l3.1, hwf.2.2⟩
    have hu1 : u j₁ = (ψ.clauses[k]'hk).l1.2 := by
      by_contra hne; exact hc_unsat (Or.inl ⟨j₁.2, hne⟩)
    have hu2 : u j₂ = (ψ.clauses[k]'hk).l2.2 := by
      by_contra hne; exact hc_unsat (Or.inr (Or.inl ⟨j₂.2, hne⟩))
    have hu3 : u j₃ = (ψ.clauses[k]'hk).l3.2 := by
      by_contra hne; exact hc_unsat (Or.inr (Or.inr ⟨j₃.2, hne⟩))
    have hlit_sp : ∀ (j : Fin ψ.numVars) (a : Bool), u j = a →
        polySparsity (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)) = d₃ + 1 ∧
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j a ^ d₃)).vars ⊆
          {setIdxX ψ.numVars j} := by
      intro j a hua
      have hact : shift b (setLitForm (R := R) isChar2 ψ.numVars j a) =
          X (setIdxX ψ.numVars j) +
            C (b (setIdxX ψ.numVars j) +
              (if isChar2 then (if a then (1 : R) else 0) else (if a then -1 else 1))) := by
        rw [setLitForm_eq, map_add, shift_X, MvPolynomial.algHom_C, algebraMap_eq, add_assoc,
          ← map_add]
      have hne0 : b (setIdxX ψ.numVars j) +
          (if isChar2 then (if a then (1 : R) else 0) else (if a then -1 else 1)) ≠ 0 := by
        cases h2 : isChar2
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢
          cases a
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hne : b (setIdxX ψ.numVars j) ≠ -1 :=
              of_decide_eq_false (by simpa [u, h2] using hua)
            intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
          · simp only [↓reduceIte]
            have heq : b (setIdxX ψ.numVars j) = -1 :=
              of_decide_eq_true (by simpa [u, h2] using hua)
            rw [heq]; have : (-1 : R) + -1 = -(2 : R) := by ring
            rw [this]; exact neg_ne_zero.2 hchar
        · simp only [↓reduceIte]
          cases a
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact of_decide_eq_false (by simpa [u, h2] using hua)
          · simp only [↓reduceIte]
            have heq : b (setIdxX ψ.numVars j) = 0 :=
              of_decide_eq_true (by simpa [u, h2] using hua)
            rw [heq, zero_add]; exact one_ne_zero
      rw [map_pow, hact]
      refine ⟨by rw [polySparsity_X_add_C_pow _ _ hg3]; simp [hne0], ?_⟩
      intro z hz
      have hsub := MvPolynomial.vars_add_subset _ _ (MvPolynomial.vars_pow _ _ hz)
      simp only [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at hsub
      exact hsub
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hwf.1; omega
    have hj13 : j₁ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₃] at this
      have := hwf.1; have := hwf.2.1; omega
    have hj23 : j₂ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hwf.2.1; omega
    have h1 := hlit_sp j₁ _ hu1; have h2 := hlit_sp j₂ _ hu2; have h3 := hlit_sp j₃ _ hu3
    have hdisj12 : Disjoint
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₃)).vars
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₃)).vars :=
      Disjoint.mono h1.2 h2.2 (by simp [(setIdxX_injective ψ.numVars).ne hj12])
    have hdisj12_3 : Disjoint
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₃) *
          shift b (setLitForm (R := R) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₃)).vars
        (shift b (setLitForm (R := R) isChar2 ψ.numVars j₃ (ψ.clauses[k]'hk).l3.2 ^ d₃)).vars :=
      Disjoint.mono ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union h1.2 h2.2)) h3.2
        (by simp [Finset.disjoint_iff_ne, (setIdxX_injective ψ.numVars).ne hj13,
          (setIdxX_injective ψ.numVars).ne hj23])
    have hRk_sp : polySparsity (shift b
        (setR (R := R) isChar2 ψ.numVars d₃ k (ψ.clauses[k]'hk) hwf)) = (d₃ + 1) ^ 3 := by
      rw [setR_eq, map_mul, map_pow, shift_X, hb0, map_zero, add_zero,
        MvPolynomial.X_pow_eq_monomial, polySparsity_monomial_mul _ one_ne_zero,
        map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
        polySparsity_mul_of_disjoint_vars hdisj12, h1.1, h2.1, h3.1]; ring
    have hle_single := Finset.single_le_sum
      (f := fun l : Fin ψ.clauses.length =>
        polySparsity (shift b (setR (R := R) isChar2 ψ.numVars d₃ l.1 (ψ.clauses[l.1]'l.2)
          (hψ.2.2.1 _ (List.getElem_mem l.2)))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))
    have := hRk_sp.ge.trans hle_single; omega
  · have hbig := set_x0_fixed_or_large_sparsity (R := R) (isChar2 := isChar2) (d₃ := d₃)
      hψ.2.2.1 hm_lt hg1 hb0
    have hd2_ge : (d₃ + 1) ^ 2 ≤ d₂ := by
      have : (d₃ + 1) ^ 2 ≤ ψ.clauses.length * (d₃ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm
      omega
    have hcube : (d₃ + 1) ^ 3 ≤ d₂ ^ 2 := by
      have h4 : (d₃ + 1) ^ 3 ≤ (d₃ + 1) ^ 2 * (d₃ + 1) ^ 2 := by
        calc (d₃ + 1) ^ 3 ≤ (d₃ + 1) * (d₃ + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
          _ = (d₃ + 1) ^ 2 * (d₃ + 1) ^ 2 := by ring
      have hsq : (d₃ + 1) ^ 2 * (d₃ + 1) ^ 2 ≤ d₂ ^ 2 := by
        rw [sq d₂]; exact Nat.mul_le_mul hd2_ge hd2_ge
      omega
    have h4 : 4 * ψ.numVars * (d₂ + 1) =
        2 * ψ.numVars * (d₂ + 1) + 2 * ψ.numVars * (d₂ + 1) := by ring
    omega

end SetAnalysis

end Papers.arxiv_2410_12251
