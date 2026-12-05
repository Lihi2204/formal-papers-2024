module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Levin, "Multivariate
   Bernstein-type Polynomials of Finitely Generated D-Modules", arXiv:2404.02069,
   https://arxiv.org/abs/2404.02069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_02069/README.md.
-/

public import Papers.arxiv_2404_02069.Basic
public import PaperLib.Order.WellQuasiOrder.ForbiddenBasis

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.RelClasses

/-!
# Free Weyl Modules, Term Orders, Leaders, Multi-Reduction, and Generalized Gröbner Bases

This module formalizes §3 (`main.tex:295–332`) of `arXiv:2404.02069`:

1. **Free `WeylAlgebra K σ`-module and basis of terms (`main.tex:295–311`)**: `FreeWeyl`, `Term`,
   `freeWeylBasis`, `freeTermBasis`, block and total orders (`termBlockOrder`, `termTotalOrder`),
   monomial scaling (`termMulMon`), bounded boxes (`blockTerms`, `ncard_blockTerms`), term
   divisibility (`termDivides`, `termQuo`, `termLcm`), and coordinate / support API (`termCoeff`,
   `termSupport`).
2. **Partitioned term orders `<_j`, leaders (`Def 3.2`), and Weyl action lemmas
   (`main.tex:304–314`)**: `termLT` (strict total order and well-foundedness), `leader` and
   `leadingCoeff`, PBW normal-ordering drop (`pbwBasis_smul_freeTermBasis_sub_mem_span`), leading
   terms of Weyl actions (`leader_pbwBasis_smul`, `weyl_smul_leader`), and multi-filtration bounds
   (`termSupport_smul_weyl_of_mem_weylMultiFilt`, `termCoeff_smul_weyl_of_mem_weylMultiFilt`).
3. **Generalized multi-reduction (`Def 3.3`), `rhoMap` (`Γe`), generalized Gröbner bases
   (`Def 3.4`), and Dickson existence (`Remark 3.5`)**: `IsMultiReducedFor`, `IsMultiReducedSet`,
   `dCoeff`, `GammaTerm`, `gammaDivides`, `rhoMap`, `IsMultiGrobnerBasisFrom`,
   `IsMultiGrobnerBasis`, `exists_isMultiGrobnerBasisFrom`, and `exists_isMultiGrobnerBasis`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_02069

open WeylAlgebra

section FreeWeylModule

/-- Finitely generated free left `WeylAlgebra K σ`-module `E` on `m` generators
(`main.tex:295`). -/
abbrev FreeWeyl (K σ : Type*) [CommSemiring K] (m : ℕ) : Type _ := Fin m → WeylAlgebra K σ

/-- A term `θ e_i` in the `K`-basis of `FreeWeyl K σ m` (`main.tex:296`). -/
abbrev Term (σ : Type*) (m : ℕ) : Type _ := WeylMonomial σ × Fin m

/-- The standard `WeylAlgebra K σ`-basis `{e_1, …, e_m}` of `FreeWeyl K σ m`. -/
noncomputable def freeWeylBasis (K σ : Type*) (m : ℕ) [CommRing K] :
    Module.Basis (Fin m) (WeylAlgebra K σ) (FreeWeyl K σ m) :=
  Pi.basisFun (WeylAlgebra K σ) (Fin m)
/-- Definitional formula for `freeWeylBasis`. -/
theorem freeWeylBasis_def (K σ : Type*) (m : ℕ) [CommRing K] :
    freeWeylBasis K σ m = Pi.basisFun (WeylAlgebra K σ) (Fin m) := by rfl
/-- Evaluation of `freeWeylBasis` at `i : Fin m`. -/
@[simp, grind =] theorem freeWeylBasis_apply (K σ : Type*) (m : ℕ) [CommRing K] (i : Fin m) :
    freeWeylBasis K σ m i = Pi.single i (1 : WeylAlgebra K σ) := by simp [freeWeylBasis_def]

/-- The `K`-basis `Θ e` of all terms `θ e_i` in `FreeWeyl K σ m` (`main.tex:295–296, 307`). -/
noncomputable def freeTermBasis (K σ : Type*) (m : ℕ) [CommRing K] :
    Module.Basis (Term σ m) K (FreeWeyl K σ m) :=
  (Pi.basis fun _ : Fin m ↦ universalPbwBasis K σ).reindex
    ((Equiv.sigmaEquivProd (Fin m) (WeylMonomial σ)).trans
      (Equiv.prodComm (Fin m) (WeylMonomial σ)))
/-- Definitional formula for `freeTermBasis`. -/
theorem freeTermBasis_def (K σ : Type*) (m : ℕ) [CommRing K] :
    freeTermBasis K σ m = (Pi.basis fun _ : Fin m ↦ universalPbwBasis K σ).reindex
      ((Equiv.sigmaEquivProd (Fin m) (WeylMonomial σ)).trans
        (Equiv.prodComm (Fin m) (WeylMonomial σ))) := by rfl
/-- Evaluation of `freeTermBasis` at a term `u = (θ, i)`. -/
@[simp, grind =] theorem freeTermBasis_apply (K σ : Type*) (m : ℕ) [CommRing K]
    (u : Term σ m) : freeTermBasis K σ m u = Pi.single u.2 (universalPbwBasis K σ u.1) := by
  rw [freeTermBasis_def, Module.Basis.reindex_apply]
  change (Pi.basis fun _ : Fin m ↦ universalPbwBasis K σ) ⟨u.2, u.1⟩ = _; rw [Pi.basis_apply]
/-- Coordinate extraction formula for `(freeTermBasis K σ m).repr`. -/
theorem freeTermBasis_repr_apply (K σ : Type*) (m : ℕ) [CommRing K]
    (f : FreeWeyl K σ m) (u : Term σ m) :
    (freeTermBasis K σ m).repr f u = (universalPbwBasis K σ).repr (f u.2) u.1 := by
  rw [freeTermBasis_def, Module.Basis.repr_reindex_apply]
  change (Pi.basis fun _ : Fin m ↦ universalPbwBasis K σ).repr f ⟨u.2, u.1⟩ = _
  rw [Pi.basis_repr]
/-- Every basis term `freeTermBasis K σ m u` is nonzero over a nontrivial ring `K`. -/
theorem freeTermBasis_ne_zero (K σ : Type*) (m : ℕ) [CommRing K] [Nontrivial K]
    (u : Term σ m) : freeTermBasis K σ m u ≠ 0 := (freeTermBasis K σ m).ne_zero u
/-- Expressing `freeTermBasis K σ m u` via the Weyl action on `freeWeylBasis`. -/
theorem freeTermBasis_eq_smul_freeWeylBasis (K σ : Type*) (m : ℕ) [CommRing K] (u : Term σ m) :
    freeTermBasis K σ m u = (universalPbwBasis K σ u.1) • freeWeylBasis K σ m u.2 := by
  rw [freeTermBasis_apply, freeWeylBasis_apply]; ext i; simp [Pi.single_apply, smul_eq_mul]

/-- The `j`-th block order `ord_j(θ e_i) = ord_j θ` of a term (`main.tex:295`). -/
def termBlockOrder {σ : Type*} {p m : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (u : Term σ m) : ℕ := monBlockOrder part j u.1
/-- Definitional formula for `termBlockOrder`. -/
theorem termBlockOrder_def {σ : Type*} {p m : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (u : Term σ m) : termBlockOrder part j u = monBlockOrder part j u.1 := by rfl
/-- Unfolding rule for `termBlockOrder`. -/
@[grind =] theorem termBlockOrder_apply {σ : Type*} {p m : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) (u : Term σ m) : termBlockOrder part j u = monBlockOrder part j u.1 := by rfl

/-- Total PBW order `ord(θ e_i) = ord θ` of a term. -/
def termTotalOrder {σ : Type*} {m : ℕ} (u : Term σ m) : ℕ := monTotalOrder u.1
/-- Definitional formula for `termTotalOrder`. -/
theorem termTotalOrder_def {σ : Type*} {m : ℕ} (u : Term σ m) :
    termTotalOrder u = monTotalOrder u.1 := by rfl
/-- Unfolding rule for `termTotalOrder`. -/
@[grind =] theorem termTotalOrder_apply {σ : Type*} {m : ℕ} (u : Term σ m) :
    termTotalOrder u = monTotalOrder u.1 := by rfl

/-- Formal product `θ u` of a Weyl monomial `θ` and a term `u = τ e_i`. -/
noncomputable def termMulMon {σ : Type*} {m : ℕ} (θ : WeylMonomial σ) (u : Term σ m) :
    Term σ m := (monMul θ u.1, u.2)
/-- Definitional formula for `termMulMon`. -/
theorem termMulMon_def {σ : Type*} {m : ℕ} (θ : WeylMonomial σ) (u : Term σ m) :
    termMulMon θ u = (monMul θ u.1, u.2) := by rfl
/-- Monomial coordinate of `termMulMon θ u`. -/
@[simp, grind =] theorem termMulMon_fst {σ : Type*} {m : ℕ} (θ : WeylMonomial σ) (u : Term σ m) :
    (termMulMon θ u).1 = monMul θ u.1 := by rfl
/-- Generator index of `termMulMon θ u`. -/
@[simp, grind =] theorem termMulMon_snd {σ : Type*} {m : ℕ} (θ : WeylMonomial σ) (u : Term σ m) :
    (termMulMon θ u).2 = u.2 := by rfl
/-- Identity action of `0` under `termMulMon`. -/
@[simp, grind =] theorem zero_termMulMon {σ : Type*} {m : ℕ} (u : Term σ m) :
    termMulMon 0 u = u := Prod.ext (zero_monMul u.1) rfl
/-- Associativity of `termMulMon` with `monMul`. -/
theorem termMulMon_termMulMon {σ : Type*} {m : ℕ} (θ₁ θ₂ : WeylMonomial σ) (u : Term σ m) :
    termMulMon θ₁ (termMulMon θ₂ u) = termMulMon (monMul θ₁ θ₂) u :=
  Prod.ext (monMul_assoc θ₁ θ₂ u.1).symm rfl
/-- Left injectivity of `termMulMon θ`. -/
@[simp, grind =] theorem termMulMon_left_inj {σ : Type*} {m : ℕ} (θ : WeylMonomial σ)
    (u v : Term σ m) : termMulMon θ u = termMulMon θ v ↔ u = v := by
  simp [termMulMon_def, Prod.ext_iff]
/-- Right injectivity of `termMulMon · u`. -/
@[simp, grind =] theorem termMulMon_right_inj {σ : Type*} {m : ℕ} (θ₁ θ₂ : WeylMonomial σ)
    (u : Term σ m) : termMulMon θ₁ u = termMulMon θ₂ u ↔ θ₁ = θ₂ := by
  simp [termMulMon_def, Prod.ext_iff]
/-- Additivity of `termBlockOrder` under `termMulMon`. -/
@[simp, grind =] theorem termBlockOrder_termMulMon {σ : Type*} {p m : ℕ} [Fintype σ]
    (part : σ → Fin p) (j : Fin p) (θ : WeylMonomial σ) (u : Term σ m) :
    termBlockOrder part j (termMulMon θ u) =
      monBlockOrder part j θ + termBlockOrder part j u := by
  simp [termBlockOrder_def, termMulMon_def, monBlockOrder_monMul]
/-- Additivity of `termTotalOrder` under `termMulMon`. -/
@[simp, grind =] theorem termTotalOrder_termMulMon {σ : Type*} {m : ℕ} (θ : WeylMonomial σ)
    (u : Term σ m) : termTotalOrder (termMulMon θ u) = monTotalOrder θ + termTotalOrder u := by
  simp [termTotalOrder_def, termMulMon_def, monTotalOrder_monMul]

/-- Partitioned bounded term box `Θ(r_1, …, r_p) e` (`main.tex:296`). -/
def blockTerms {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (m : ℕ) (r : Fin p → ℕ) :
    Set (Term σ m) := {u | ∀ j, termBlockOrder part j u ≤ r j}
/-- Definitional formula for `blockTerms`. -/
theorem blockTerms_def {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (m : ℕ)
    (r : Fin p → ℕ) : blockTerms part m r = {u | ∀ j, termBlockOrder part j u ≤ r j} := by rfl
/-- Membership characterization for `blockTerms`. -/
@[simp, grind =] theorem mem_blockTerms_iff {σ : Type*} {p : ℕ} [Fintype σ]
    {part : σ → Fin p} {m : ℕ} {r : Fin p → ℕ} {u : Term σ m} :
    u ∈ blockTerms part m r ↔ ∀ j, termBlockOrder part j u ≤ r j := by rfl
/-- Monotonicity of `blockTerms` in the bound `r`. -/
theorem blockTerms_mono {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (m : ℕ)
    {r₁ r₂ : Fin p → ℕ} (h : r₁ ≤ r₂) : blockTerms part m r₁ ⊆ blockTerms part m r₂ :=
  fun _ hu j ↦ (hu j).trans (h j)
/-- Closure of `blockTerms` under `termMulMon` with added bounds. -/
theorem termMulMon_mem_blockTerms {σ : Type*} {p : ℕ} [Fintype σ] {part : σ → Fin p} {m : ℕ}
    {r₁ r₂ : Fin p → ℕ} {θ : WeylMonomial σ} {u : Term σ m}
    (hθ : θ ∈ blockMonomials part r₁) (hu : u ∈ blockTerms part m r₂) :
    termMulMon θ u ∈ blockTerms part m (r₁ + r₂) := fun j ↦ by
  rw [termBlockOrder_termMulMon]; exact Nat.add_le_add ((mem_blockMonomials_iff).mp hθ j) (hu j)
/-- Product decomposition of `blockTerms` as `blockMonomials part r ×ˢ Set.univ`. -/
theorem blockTerms_eq_prod {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (m : ℕ)
    (r : Fin p → ℕ) :
    blockTerms part m r = blockMonomials part r ×ˢ (Set.univ : Set (Fin m)) := by
  ext ⟨θ, i⟩; simp [blockTerms_def, blockMonomials_def, termBlockOrder_def]
/-- Every bounded term box `blockTerms part m r` is finite. -/
theorem finite_blockTerms {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (m : ℕ)
    (r : Fin p → ℕ) : (blockTerms part m r).Finite := by
  rw [blockTerms_eq_prod]; exact (finite_blockMonomials part r).prod Set.finite_univ
/-- Exact stars-and-bars cardinality of `blockTerms part m r`. -/
theorem ncard_blockTerms {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (m : ℕ)
    (r : Fin p → ℕ) :
    (blockTerms part m r).ncard = m *
      ∏ j : Fin p, (r j + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j) := by
  rw [blockTerms_eq_prod, Set.ncard_prod, Set.ncard_univ, Nat.card_fin, ncard_blockMonomials,
    mul_comm]

/-- Divisibility of terms `v | u` (`main.tex:297`): same generator index and `v.1 | u.1`. -/
def termDivides {σ : Type*} {m : ℕ} (v u : Term σ m) : Prop := v.2 = u.2 ∧ monDivides v.1 u.1
/-- Definitional formula for `termDivides`. -/
theorem termDivides_def {σ : Type*} {m : ℕ} (v u : Term σ m) :
    termDivides v u = (v.2 = u.2 ∧ monDivides v.1 u.1) := by rfl
/-- Unfolding equivalence for `termDivides`. -/
@[simp, grind =] theorem termDivides_iff {σ : Type*} {m : ℕ} {v u : Term σ m} :
    termDivides v u ↔ v.2 = u.2 ∧ monDivides v.1 u.1 := by rfl
/-- Reflexivity of `termDivides`. -/
theorem termDivides_refl {σ : Type*} {m : ℕ} (u : Term σ m) : termDivides u u :=
  ⟨rfl, monDivides_refl u.1⟩
/-- Transitivity of `termDivides`. -/
theorem termDivides_trans {σ : Type*} {m : ℕ} {w v u : Term σ m}
    (h₁ : termDivides w v) (h₂ : termDivides v u) : termDivides w u :=
  ⟨h₁.1.trans h₂.1, monDivides_trans h₁.2 h₂.2⟩
/-- Antisymmetry of `termDivides`. -/
theorem termDivides_antisymm {σ : Type*} {m : ℕ} {v u : Term σ m}
    (h₁ : termDivides v u) (h₂ : termDivides u v) : v = u :=
  Prod.ext (monDivides_antisymm h₁.2 h₂.2) h₁.1
/-- Every term `u` divides `termMulMon θ u`. -/
theorem termDivides_termMulMon {σ : Type*} {m : ℕ} (θ : WeylMonomial σ) (u : Term σ m) :
    termDivides u (termMulMon θ u) := ⟨rfl, monDivides_monMul_right θ u.1⟩
/-- Term divisibility implies block-order inequality. -/
theorem termBlockOrder_le_of_termDivides {σ : Type*} {p m : ℕ} [Fintype σ]
    (part : σ → Fin p) (j : Fin p) {v u : Term σ m} (h : termDivides v u) :
    termBlockOrder part j v ≤ termBlockOrder part j u :=
  monBlockOrder_le_of_monDivides part j h.2
/-- Term divisibility implies total-order inequality. -/
theorem termTotalOrder_le_of_termDivides {σ : Type*} {m : ℕ} {v u : Term σ m}
    (h : termDivides v u) : termTotalOrder v ≤ termTotalOrder u :=
  monTotalOrder_le_of_monDivides h.2

/-- Quotient monomial `u / v` of two terms (`main.tex:297`). -/
noncomputable def termQuo {σ : Type*} {m : ℕ} (u v : Term σ m) : WeylMonomial σ := monQuo u.1 v.1
/-- Definitional formula for `termQuo`. -/
theorem termQuo_def {σ : Type*} {m : ℕ} (u v : Term σ m) : termQuo u v = monQuo u.1 v.1 := by rfl
/-- Unfolding rule for `termQuo`. -/
@[grind =] theorem termQuo_apply {σ : Type*} {m : ℕ} (u v : Term σ m) :
    termQuo u v = monQuo u.1 v.1 := by rfl
/-- When `termDivides v u`, `termMulMon (termQuo u v) v = u`. -/
theorem termMulMon_termQuo {σ : Type*} {m : ℕ} {v u : Term σ m} (h : termDivides v u) :
    termMulMon (termQuo u v) v = u := Prod.ext (monMul_monQuo h.2) h.1
/-- Characterization `termDivides v u ↔ ∃ θ, termMulMon θ v = u`. -/
theorem termDivides_iff_exists_termMulMon {σ : Type*} {m : ℕ} {v u : Term σ m} :
    termDivides v u ↔ ∃ θ : WeylMonomial σ, termMulMon θ v = u :=
  ⟨fun h ↦ ⟨termQuo u v, termMulMon_termQuo h⟩, fun ⟨θ, hθ⟩ ↦ hθ ▸ termDivides_termMulMon θ v⟩
/-- Dividing `termMulMon θ u` by `u` recovers `θ`. -/
@[simp] theorem termQuo_termMulMon {σ : Type*} {m : ℕ} (θ : WeylMonomial σ) (u : Term σ m) :
    termQuo (termMulMon θ u) u = θ := by simp [termQuo_def, termMulMon_def, monQuo_monMul_right]
/-- Block-order additivity for `termQuo` under `termDivides`. -/
theorem termBlockOrder_termQuo {σ : Type*} {p m : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {v u : Term σ m} (h : termDivides v u) :
    monBlockOrder part j (termQuo u v) + termBlockOrder part j v = termBlockOrder part j u :=
  monBlockOrder_monQuo part j h.2
/-- Total-order additivity for `termQuo` under `termDivides`. -/
theorem termTotalOrder_termQuo {σ : Type*} {m : ℕ} {v u : Term σ m} (h : termDivides v u) :
    monTotalOrder (termQuo u v) + termTotalOrder v = termTotalOrder u :=
  monTotalOrder_monQuo h.2

/-- Least common multiple of two terms (`main.tex:299–303`), returning `none` if indices differ.
-/
noncomputable def termLcm {σ : Type*} {m : ℕ} (u v : Term σ m) : Option (Term σ m) :=
  if u.2 = v.2 then some (monLcm u.1 v.1, u.2) else none
/-- Definitional formula for `termLcm`. -/
theorem termLcm_def {σ : Type*} {m : ℕ} (u v : Term σ m) :
    termLcm u v = if u.2 = v.2 then some (monLcm u.1 v.1, u.2) else none := by rfl
/-- Characterization of `termLcm u v = some w`. -/
theorem termLcm_eq_some_iff {σ : Type*} {m : ℕ} {u v w : Term σ m} :
    termLcm u v = some w ↔ u.2 = v.2 ∧ w = (monLcm u.1 v.1, u.2) := by
  rw [termLcm_def]; split_ifs with h <;> simp [h, eq_comm]
/-- Characterization of `termLcm u v = none`. -/
theorem termLcm_eq_none_iff {σ : Type*} {m : ℕ} {u v : Term σ m} :
    termLcm u v = none ↔ u.2 ≠ v.2 := by rw [termLcm_def]; split_ifs with h <;> simp [h]
/-- Formula for `termLcm u v` when `u.2 = v.2`. -/
theorem termLcm_eq_some_of_eq {σ : Type*} {m : ℕ} {u v : Term σ m} (h : u.2 = v.2) :
    termLcm u v = some (monLcm u.1 v.1, u.2) := termLcm_eq_some_iff.mpr ⟨h, rfl⟩
/-- Left factor divides `termLcm`. -/
theorem termDivides_left_of_termLcm_eq_some {σ : Type*} {m : ℕ} {u v w : Term σ m}
    (h : termLcm u v = some w) : termDivides u w := by
  rcases termLcm_eq_some_iff.mp h with ⟨_, rfl⟩; exact ⟨rfl, monDivides_monLcm_left u.1 v.1⟩
/-- Right factor divides `termLcm`. -/
theorem termDivides_right_of_termLcm_eq_some {σ : Type*} {m : ℕ} {u v w : Term σ m}
    (h : termLcm u v = some w) : termDivides v w := by
  rcases termLcm_eq_some_iff.mp h with ⟨heq, rfl⟩
  exact ⟨heq.symm, monDivides_monLcm_right u.1 v.1⟩
/-- Universal property of `termLcm`. -/
theorem termLcm_minimal {σ : Type*} {m : ℕ} {u v τ : Term σ m}
    (hu : termDivides u τ) (hv : termDivides v τ) :
    ∃ w : Term σ m, termLcm u v = some w ∧ termDivides w τ :=
  ⟨(monLcm u.1 v.1, u.2), termLcm_eq_some_of_eq (hu.1.trans hv.1.symm),
    ⟨hu.1, monLcm_minimal hu.2 hv.2⟩⟩
/-- Commutativity of `termLcm`. -/
theorem termLcm_comm {σ : Type*} {m : ℕ} (u v : Term σ m) : termLcm u v = termLcm v u := by
  rcases eq_or_ne u.2 v.2 with h | h
  · rw [termLcm_eq_some_of_eq h, termLcm_eq_some_of_eq h.symm, monLcm_comm, h]
  · rw [termLcm_eq_none_iff.mpr h, termLcm_eq_none_iff.mpr h.symm]
/-- Idempotence of `termLcm`. -/
@[simp] theorem termLcm_self {σ : Type*} {m : ℕ} (u : Term σ m) : termLcm u u = some u := by
  rw [termLcm_eq_some_of_eq rfl, monLcm_self]

/-- The coefficient of a term `u : Term σ m` in `f : FreeWeyl K σ m` (`main.tex:309`). -/
noncomputable def termCoeff (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) (u : Term σ m) : K := (freeTermBasis K σ m).repr f u
/-- Definitional formula for `termCoeff`. -/
theorem termCoeff_def (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) (u : Term σ m) : termCoeff K f u = (freeTermBasis K σ m).repr f u := by
  rfl
/-- Componentwise PBW formula for `termCoeff`. -/
theorem termCoeff_eq_weyl_repr (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K f u = (universalPbwBasis K σ).repr (f u.2) u.1 :=
  freeTermBasis_repr_apply K σ m f u

/-- Finite support of terms appearing in `f : FreeWeyl K σ m` (`main.tex:309–311`). -/
noncomputable def termSupport (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) : Finset (Term σ m) := ((freeTermBasis K σ m).repr f).support
/-- Definitional formula for `termSupport`. -/
theorem termSupport_def (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) : termSupport K f = ((freeTermBasis K σ m).repr f).support := by rfl
/-- A term appears in `termSupport K f` iff its coefficient is nonzero. -/
@[simp, grind =] theorem mem_termSupport_iff (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    {f : FreeWeyl K σ m} {u : Term σ m} : u ∈ termSupport K f ↔ termCoeff K f u ≠ 0 := by
  simp [termSupport_def, termCoeff_def]
/-- Coefficient of `0` is `0`. -/
@[simp] theorem termCoeff_zero (K : Type*) [CommRing K] {σ : Type*} {m : ℕ} (u : Term σ m) :
    termCoeff K (0 : FreeWeyl K σ m) u = 0 := by simp [termCoeff_def]
/-- Support of `0` is empty. -/
@[simp] theorem termSupport_zero (K : Type*) [CommRing K] {σ : Type*} {m : ℕ} :
    termSupport K (0 : FreeWeyl K σ m) = ∅ := by simp [termSupport_def]
/-- `termSupport K f` is empty iff `f = 0`. -/
theorem termSupport_eq_empty_iff (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) : termSupport K f = ∅ ↔ f = 0 := by simp [termSupport_def]
/-- `termSupport K f` is nonempty iff `f ≠ 0`. -/
theorem termSupport_nonempty_iff (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) : (termSupport K f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, termSupport_eq_empty_iff]
/-- Unique expansion of `f : FreeWeyl K σ m` over `termSupport K f` (`main.tex:309`). -/
theorem sum_termSupport (K : Type*) [CommRing K] {σ : Type*} {m : ℕ} (f : FreeWeyl K σ m) :
    ∑ u ∈ termSupport K f, termCoeff K f u • freeTermBasis K σ m u = f := by
  simpa [termSupport_def, termCoeff_def, Finsupp.linearCombination_apply, Finsupp.sum] using
    (freeTermBasis K σ m).linearCombination_repr f
/-- Linearity of `termCoeff` under `K`-scalar multiplication. -/
@[simp] theorem termCoeff_smul (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (c : K) (f : FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K (c • f) u = c * termCoeff K f u := by simp [termCoeff_def]
/-- Additivity of `termCoeff`. -/
@[simp] theorem termCoeff_add (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f g : FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K (f + g) u = termCoeff K f u + termCoeff K g u := by simp [termCoeff_def]
/-- Subtracting elements subtracts their `termCoeff`s. -/
@[simp] theorem termCoeff_sub (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f g : FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K (f - g) u = termCoeff K f u - termCoeff K g u := by simp [termCoeff_def]
/-- Negation negates `termCoeff`. -/
@[simp] theorem termCoeff_neg (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (f : FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K (-f) u = -termCoeff K f u := by simp [termCoeff_def]
/-- Extensionality via `termCoeff`. -/
theorem ext_termCoeff (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    {f g : FreeWeyl K σ m} (h : ∀ u : Term σ m, termCoeff K f u = termCoeff K g u) : f = g :=
  (freeTermBasis K σ m).repr.injective (Finsupp.ext h)
/-- `termCoeff` of a basis element `freeTermBasis K σ m u` at `v`. -/
theorem termCoeff_freeTermBasis (K : Type*) [CommRing K] {σ : Type*} {m : ℕ} (u v : Term σ m) :
    termCoeff K (freeTermBasis K σ m u) v = by classical exact if u = v then 1 else 0 := by
  classical rw [termCoeff_def, Module.Basis.repr_self, Finsupp.single_apply]
/-- `termCoeff` of `freeTermBasis K σ m u` at itself is `1`. -/
theorem termCoeff_freeTermBasis_self (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (u : Term σ m) : termCoeff K (freeTermBasis K σ m u) u = 1 := by
  rw [termCoeff_def, Module.Basis.repr_self, Finsupp.single_eq_same]
/-- Support of `freeTermBasis K σ m u` is `{u}` when `[Nontrivial K]`. -/
theorem termSupport_freeTermBasis (K : Type*) [CommRing K] [Nontrivial K]
    {σ : Type*} {m : ℕ} (u : Term σ m) : termSupport K (freeTermBasis K σ m u) = {u} := by
  rw [termSupport_def, Module.Basis.repr_self]; simp

/-- Any term in `termSupport K (f + g)` lies in `termSupport K f` or `termSupport K g`. -/
theorem mem_termSupport_add_subset (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    {f g : FreeWeyl K σ m} {w : Term σ m} (hw : w ∈ termSupport K (f + g)) :
    w ∈ termSupport K f ∨ w ∈ termSupport K g := by
  by_contra hnot; simp only [mem_termSupport_iff, not_or, not_not] at hnot
  exact (mem_termSupport_iff K).mp hw (by rw [termCoeff_add, hnot.1, hnot.2, add_zero])
/-- Any term in `termSupport K (f - g)` lies in `termSupport K f` or `termSupport K g`. -/
theorem mem_termSupport_sub_subset (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    {f g : FreeWeyl K σ m} {w : Term σ m} (hw : w ∈ termSupport K (f - g)) :
    w ∈ termSupport K f ∨ w ∈ termSupport K g := by
  by_contra hnot; simp only [mem_termSupport_iff, not_or, not_not] at hnot
  exact (mem_termSupport_iff K).mp hw (by rw [termCoeff_sub, hnot.1, hnot.2, sub_zero])
/-- Support of `c • f` is contained in `termSupport K f`. -/
theorem termSupport_smul_subset (K : Type*) [CommRing K] {σ : Type*} {m : ℕ}
    (c : K) (f : FreeWeyl K σ m) : termSupport K (c • f) ⊆ termSupport K f := by
  simp only [termSupport_def, map_smul]; exact Finsupp.support_smul
/-- Support of `c • f` equals `termSupport K f` when `c ≠ 0` and `[NoZeroDivisors K]`. -/
@[simp] theorem termSupport_smul_of_ne_zero (K : Type*) [CommRing K] [NoZeroDivisors K]
    {σ : Type*} {m : ℕ} {c : K} (hc : c ≠ 0) (f : FreeWeyl K σ m) :
    termSupport K (c • f) = termSupport K f := by ext w; simp [mem_termSupport_iff, hc]

private lemma termCoeff_sum {K σ : Type*} {m : ℕ} [CommRing K] {ι : Type*} (s : Finset ι)
    (g : ι → FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K (∑ x ∈ s, g x) u = ∑ x ∈ s, termCoeff K (g x) u := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Every element in the `K`-span of `(freeTermBasis K σ m) '' P` has `termSupport ⊆ P`. -/
theorem termSupport_subset_of_mem_span_freeTermBasis {K σ : Type*} {m : ℕ} [CommRing K]
    {P : Set (Term σ m)} {h : FreeWeyl K σ m}
    (hh : h ∈ Submodule.span K ((freeTermBasis K σ m) '' P)) :
    ∀ w ∈ termSupport K h, w ∈ P := by
  classical
  refine Submodule.span_induction (p := fun z _ ↦ ∀ w ∈ termSupport K z, w ∈ P) ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨v, hv, rfl⟩ w hw
    by_cases hvw : v = w
    · exact hvw ▸ hv
    · exfalso; apply (mem_termSupport_iff K).mp hw
      rw [termCoeff_freeTermBasis]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hvw
  · intro w hw; simp at hw
  · intro x y _ _ hx hy w hw
    rcases mem_termSupport_add_subset K hw with hwx | hwy <;> [exact hx w hwx; exact hy w hwy]
  · intro c x _ hx w hw; exact hx w (termSupport_smul_subset K c x hw)

end FreeWeylModule

section TermOrdersAndLeaders

/-- The `j`-th partitioned term order `<_j` on `Term σ m` (`main.tex:304–305`):
`(θ, i) <_j (θ', k)` iff `θ <_j θ'` or `θ = θ' ∧ i < k`. -/
def termLT {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    (u v : Term σ m) : Prop := monLT part j u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)
/-- Definitional formula for `termLT`. -/
theorem termLT_def {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (u v : Term σ m) :
    termLT part j u v = (monLT part j u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)) := by rfl
/-- Unfolding equivalence for `termLT`. -/
@[simp, grind =] theorem termLT_iff {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (u v : Term σ m) :
    termLT part j u v ↔ monLT part j u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2) := by rfl

/-- Each term order `termLT part j` is a strict total order on `Term σ m`. -/
theorem isStrictTotalOrder_termLT {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) : IsStrictTotalOrder (Term σ m) (termLT part j) where
  irrefl u hu := by
    rcases hu with hm | ⟨_, hf⟩ <;> [exact monLT_irrefl part j u.1 hm; exact lt_irrefl u.2 hf]
  trans u v w huv hvw := by
    rcases huv with h1 | ⟨e1, l1⟩ <;> rcases hvw with h2 | ⟨e2, l2⟩
    · exact Or.inl (monLT_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lt_trans l1 l2⟩
  trichotomous u v h1 h2 := by
    rcases monLT_trichotomous part j u.1 v.1 with hlt | heq | hgt
    · exact absurd (Or.inl hlt) h1
    · rcases lt_trichotomy u.2 v.2 with hi | hi | hi
      · exact absurd (Or.inr ⟨heq, hi⟩) h1
      · exact Prod.ext heq hi
      · exact absurd (Or.inr ⟨heq.symm, hi⟩) h2
    · exact absurd (Or.inl hgt) h2

/-- Each term order `termLT part j` is well-founded. -/
theorem wellFoundedLT_termLT {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) : WellFounded (termLT (m := m) part j) := by
  have hrel : termLT (m := m) part j =
      fun u v : Term σ m ↦ Prod.Lex (monLT part j) (· < ·) (u.1, u.2) (v.1, v.2) := by
    funext u v; exact propext (by simp [termLT_iff, Prod.lex_iff])
  rw [hrel]
  exact InvImage.wf (fun u : Term σ m ↦ (u.1, u.2))
    (WellFounded.prod_lex (wellFoundedLT_monLT part j) wellFounded_lt)

/-- Irreflexivity of `termLT`. -/
theorem termLT_irrefl {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (u : Term σ m) : ¬ termLT part j u u :=
  (isStrictTotalOrder_termLT part j).irrefl u
/-- Transitivity of `termLT`. -/
theorem termLT_trans {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {j : Fin p} {u v w : Term σ m}
    (huv : termLT part j u v) (hvw : termLT part j v w) : termLT part j u w :=
  (isStrictTotalOrder_termLT part j).trans u v w huv hvw
/-- Asymmetry of `termLT`. -/
theorem termLT_asymm {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {j : Fin p} {u v : Term σ m}
    (h : termLT part j u v) : ¬ termLT part j v u :=
  fun h' ↦ termLT_irrefl part j u (termLT_trans h h')
/-- Trichotomy of `termLT`. -/
theorem termLT_trichotomous {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (u v : Term σ m) :
    termLT part j u v ∨ u = v ∨ termLT part j v u := by
  rcases monLT_trichotomous part j u.1 v.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy u.2 v.2 with hi | hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inl (Prod.ext h hi))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hi⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Left translation compatibility of `termLT` under `termMulMon`. -/
theorem termLT_mul_left {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (θ : WeylMonomial σ) {u v : Term σ m}
    (h : termLT part j u v) : termLT part j (termMulMon θ u) (termMulMon θ v) := by
  rcases h with hmon | ⟨heq, hi⟩
  · exact Or.inl (monLT_add_left part j θ hmon)
  · exact Or.inr ⟨by simp [heq], hi⟩
/-- Right translation compatibility of `termLT` under `termMulMon`. -/
theorem termLT_mul_right {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (u : Term σ m) {θ₁ θ₂ : WeylMonomial σ}
    (h : monLT part j θ₁ θ₂) : termLT part j (termMulMon θ₁ u) (termMulMon θ₂ u) :=
  Or.inl (monLT_add_right part j u.1 h)
/-- Multiplying by a nonzero monomial strictly increases a term under every `termLT part j`. -/
theorem termLT_self_mul_of_ne_zero {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (u : Term σ m) {θ : WeylMonomial σ} (hθ : θ ≠ 0) :
    termLT part j u (termMulMon θ u) := by
  simpa only [termLT_iff, termMulMon_fst] using
    Or.inl (by simpa [monMul_comm] using monLT_self_monMul_of_ne_zero part j u.1 hθ)
/-- Proper term divisibility implies `termLT part j` for every `j`. -/
theorem termLT_of_termDivides_ne {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {v u : Term σ m} (hdiv : termDivides v u) (hne : v ≠ u) :
    termLT part j v u :=
  Or.inl (monLT_of_divides_ne part j hdiv.2 fun h1 ↦ hne (Prod.ext h1 hdiv.1))
/-- `termLT part j u v` implies `termBlockOrder part j u ≤ termBlockOrder part j v`. -/
theorem termBlockOrder_le_of_termLT {σ : Type*} {p m : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {j : Fin p} {u v : Term σ m} (h : termLT part j u v) :
    termBlockOrder part j u ≤ termBlockOrder part j v := by
  rcases h with hmon | ⟨heq, _⟩
  · exact monBlockOrder_le_of_monLT hmon
  · simp [termBlockOrder_def, heq]
/-- Block-domination and strict total-order drop criterion on terms. -/
theorem termLT_of_blockOrder_le_and_totalOrder_lt {σ : Type*} {p m : ℕ} [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {u v : Term σ m}
    (hle : ∀ i, termBlockOrder part i u ≤ termBlockOrder part i v)
    (hlt : termTotalOrder u < termTotalOrder v) : termLT part j u v :=
  Or.inl (monLT_of_blockOrder_le_and_totalOrder_lt part j hle hlt)

private lemma finset_exists_max_of_sto {α : Type*} (r : α → α → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htri : ∀ a b, r a b ∨ a = b ∨ r b a)
    (S : Finset α) (hS : S.Nonempty) : ∃ u ∈ S, ∀ w ∈ S, r w u ∨ w = u := by
  classical induction S using Finset.induction with
  | empty => simp at hS
  | @insert a S' _ ih =>
    rcases S'.eq_empty_or_nonempty with rfl | hS'
    · exact ⟨a, Finset.mem_singleton_self a, fun w hw ↦ Or.inr (Finset.mem_singleton.mp hw)⟩
    · obtain ⟨u, huS', hmax⟩ := ih hS'
      rcases htri a u with hlt | rfl | hgt
      · exact ⟨u, Finset.mem_insert_of_mem huS', fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw' <;> [exact Or.inl hlt; exact hmax w hw']⟩
      · exact ⟨a, Finset.mem_insert_of_mem huS', fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw' <;> [exact Or.inr rfl; exact hmax w hw']⟩
      · refine ⟨a, Finset.mem_insert_self a S', fun w hw ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Or.inr rfl
        · rcases hmax w hw' with hwu | rfl <;>
            [exact Or.inl (htrans w u a hwu hgt); exact Or.inl hgt]

/-- Existence of a unique `<_j`-maximum term in `termSupport K f` when `f ≠ 0`. -/
theorem exists_max_termSupport {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    ∃ u ∈ termSupport K f, ∀ w ∈ termSupport K f, termLT part j w u ∨ w = u :=
  finset_exists_max_of_sto (termLT part j) (fun _ _ _ ↦ termLT_trans)
    (termLT_trichotomous part j) (termSupport K f) ((termSupport_nonempty_iff K f).mpr hf)

/-- **Definition 3.2 (`main.tex:312–314`)**: the `j`-th leader `u_f^{(j)}` of a nonzero element
`f : FreeWeyl K σ m` with respect to `termLT part j`. -/
noncomputable def leader (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    Term σ m :=
  Classical.choose (exists_max_termSupport (K := K) part j hf)
/-- Definitional formula for `leader`. -/
theorem leader_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leader K part j hf = Classical.choose (exists_max_termSupport (K := K) part j hf) := by rfl
/-- The `j`-th leader of `f` lies in `termSupport K f`. -/
theorem leader_mem_termSupport {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leader K part j hf ∈ termSupport K f :=
  (Classical.choose_spec (exists_max_termSupport (K := K) part j hf)).1
/-- Every term in `termSupport K f` is `≤_j leader K part j hf`. -/
theorem termLT_or_eq_leader_of_mem {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0)
    {w : Term σ m} (hw : w ∈ termSupport K f) :
    termLT part j w (leader K part j hf) ∨ w = leader K part j hf :=
  (Classical.choose_spec (exists_max_termSupport (K := K) part j hf)).2 w hw
/-- Uniqueness of the `j`-th leader among terms in `termSupport K f`. -/
theorem eq_leader_of_mem_of_forall {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] {part : σ → Fin p} {j : Fin p} {f : FreeWeyl K σ m} (hf : f ≠ 0)
    {u : Term σ m} (hu : u ∈ termSupport K f)
    (hmax : ∀ w ∈ termSupport K f, termLT part j w u ∨ w = u) : leader K part j hf = u := by
  rcases termLT_or_eq_leader_of_mem part j hf hu with hlt1 | heq1
  · rcases hmax (leader K part j hf) (leader_mem_termSupport part j hf) with hlt2 | heq2
    · exact absurd (termLT_trans hlt1 hlt2) (termLT_irrefl part j u)
    · exact heq2
  · exact heq1.symm
/-- No term in `termSupport K f` is strictly greater than `leader K part j hf`. -/
theorem not_termLT_leader_of_mem {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0)
    {w : Term σ m} (hw : w ∈ termSupport K f) : ¬ termLT part j (leader K part j hf) w := by
  rcases termLT_or_eq_leader_of_mem part j hf hw with h | h
  · exact termLT_asymm h
  · rw [h]; exact termLT_irrefl part j _
/-- Every term in `termSupport K f` has `j`-th block order at most `leader K part j hf`. -/
theorem termBlockOrder_le_leader_of_mem {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0)
    {w : Term σ m} (hw : w ∈ termSupport K f) :
    termBlockOrder part j w ≤ termBlockOrder part j (leader K part j hf) := by
  rcases termLT_or_eq_leader_of_mem part j hf hw with h | h
  · exact termBlockOrder_le_of_termLT h
  · simp [h]
/-- For every `i j : Fin p`, `ord_i(u_f^{(j)}) ≤ ord_i(u_f^{(i)})`. -/
theorem termBlockOrder_leader_le {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (i j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    termBlockOrder part i (leader K part j hf) ≤ termBlockOrder part i (leader K part i hf) :=
  termBlockOrder_le_leader_of_mem part i hf (leader_mem_termSupport part j hf)
/-- Congruence for `leader`. -/
theorem leader_congr {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {f₁ f₂ : FreeWeyl K σ m} (h : f₁ = f₂)
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) : leader K part j hf₁ = leader K part j hf₂ := by
  subst h; rfl
/-- The `j`-th leader of a basis term `freeTermBasis K σ m u` is `u`. -/
theorem leader_freeTermBasis (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Nontrivial K] [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p) (u : Term σ m) :
    leader K part j (freeTermBasis_ne_zero K σ m u) = u := by
  refine eq_leader_of_mem_of_forall _ ?_ fun w hw ↦ ?_
  · rw [termSupport_freeTermBasis, Finset.mem_singleton]
  · rw [termSupport_freeTermBasis, Finset.mem_singleton] at hw; exact Or.inr hw

/-- **Definition 3.2 (`main.tex:314`)**: the `j`-th leading coefficient `lc_j(f)` of a nonzero
element `f : FreeWeyl K σ m`. -/
noncomputable def leadingCoeff (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) : K :=
  termCoeff K f (leader K part j hf)
/-- Definitional formula for `leadingCoeff`. -/
theorem leadingCoeff_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leadingCoeff K part j hf = termCoeff K f (leader K part j hf) := by rfl
/-- The leading coefficient `leadingCoeff K part j hf` is nonzero. -/
theorem leadingCoeff_ne_zero (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leadingCoeff K part j hf ≠ 0 :=
  (mem_termSupport_iff K).mp (leader_mem_termSupport part j hf)
/-- The leading coefficient of `freeTermBasis K σ m u` is `1`. -/
theorem leadingCoeff_freeTermBasis (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Nontrivial K] [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p) (u : Term σ m) :
    leadingCoeff K part j (freeTermBasis_ne_zero K σ m u) = 1 := by
  rw [leadingCoeff_def, leader_freeTermBasis, termCoeff_freeTermBasis_self]
/-- Scaling by a nonzero scalar preserves the leader over a domain. -/
theorem leader_smul_of_ne_zero {K σ : Type*} {p m : ℕ} [CommRing K] [IsDomain K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    {c : K} (hc : c ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leader K part j (smul_ne_zero hc hf) = leader K part j hf := by
  refine eq_leader_of_mem_of_forall _ ?_ fun w hw ↦ ?_
  · rw [termSupport_smul_of_ne_zero K hc]; exact leader_mem_termSupport part j hf
  · rw [termSupport_smul_of_ne_zero K hc] at hw; exact termLT_or_eq_leader_of_mem part j hf hw
/-- Scaling by a nonzero scalar scales the leading coefficient over a domain. -/
theorem leadingCoeff_smul_of_ne_zero {K σ : Type*} {p m : ℕ} [CommRing K] [IsDomain K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    {c : K} (hc : c ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leadingCoeff K part j (smul_ne_zero hc hf) = c * leadingCoeff K part j hf := by
  rw [leadingCoeff_def, leader_smul_of_ne_zero part j hc hf, termCoeff_smul, leadingCoeff_def]
/-- Subtracting the leading term removes `leader K part j hf` and leaves strictly smaller terms.
-/
theorem termSupport_sub_leadingTerm_lt {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    ∀ w ∈ termSupport K
        (f - leadingCoeff K part j hf • freeTermBasis K σ m (leader K part j hf)),
      termLT part j w (leader K part j hf) := by
  intro w hw
  have hne : w ≠ leader K part j hf := by
    intro heq; apply (mem_termSupport_iff K).mp hw; subst heq
    rw [termCoeff_sub, termCoeff_smul, termCoeff_freeTermBasis_self, mul_one, leadingCoeff_def,
      sub_self]
  rcases mem_termSupport_sub_subset K hw with hwf | hwl
  · rcases termLT_or_eq_leader_of_mem part j hf hwf with hlt | heq
    · exact hlt
    · exact absurd heq hne
  · have hwl' := (mem_termSupport_iff K).mp (termSupport_smul_subset K _ _ hwl)
    rw [termCoeff_freeTermBasis] at hwl'
    by_cases heq : leader K part j hf = w
    · exact absurd heq.symm hne
    · simp [heq] at hwl'

/-- **PBW normal-ordering drop on `FreeWeyl`**:
`(universalPbwBasis K σ θ) • freeTermBasis K σ m u - freeTermBasis K σ m (termMulMon θ u)`
is a `K`-linear combination of `freeTermBasis K σ m w` with non-increasing block orders and
strictly smaller total order (`w.2 = u.2`). -/
theorem pbwBasis_smul_freeTermBasis_sub_mem_span {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) (θ : WeylMonomial σ) (u : Term σ m) :
    (universalPbwBasis K σ θ) • freeTermBasis K σ m u -
      freeTermBasis K σ m (termMulMon θ u) ∈ Submodule.span K ((freeTermBasis K σ m) ''
        {w : Term σ m | w.2 = u.2 ∧
          (∀ i, termBlockOrder part i w ≤ monBlockOrder part i θ + termBlockOrder part i u) ∧
          termTotalOrder w < monTotalOrder θ + termTotalOrder u}) := by
  have hdiff : (universalPbwBasis K σ θ) • freeTermBasis K σ m u -
      freeTermBasis K σ m (termMulMon θ u) = Pi.single u.2 (universalPbwBasis K σ θ *
        universalPbwBasis K σ u.1 - universalPbwBasis K σ (monMul θ u.1)) := by
    rw [freeTermBasis_apply, freeTermBasis_apply, termMulMon_fst, termMulMon_snd]
    ext k; by_cases hk : k = u.2 <;> simp [hk, smul_eq_mul]
  rw [hdiff]
  refine Submodule.span_induction (p := fun a _ ↦ Pi.single u.2 a ∈ Submodule.span K
      ((freeTermBasis K σ m) '' {w : Term σ m | w.2 = u.2 ∧ (∀ i, termBlockOrder part i w ≤
        monBlockOrder part i θ + termBlockOrder part i u) ∧
        termTotalOrder w < monTotalOrder θ + termTotalOrder u}))
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [Pi.single_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by
      have hsm : (Pi.single u.2 (c • x) : FreeWeyl K σ m) = c • Pi.single u.2 x := by
        ext k; simp [Pi.single_apply]
      rw [hsm]; exact Submodule.smul_mem _ c hx)
    (pbwBasis_mul_sub_monMul_mem_span (K := K) part θ u.1)
  rintro _ ⟨τ, ⟨hblock, htot⟩, rfl⟩
  refine Submodule.subset_span ⟨(τ, u.2), ⟨rfl, fun i ↦ ?_, ?_⟩, ?_⟩
  · simpa [termBlockOrder_def, monBlockOrder_monMul] using hblock i
  · simpa [termTotalOrder_def, monTotalOrder_monMul] using htot
  · rw [freeTermBasis_apply]

/-- Term-order form of `pbwBasis_smul_freeTermBasis_sub_mem_span`: every remainder term `w` is
strictly smaller than `termMulMon θ u` in EVERY `termLT part j`. -/
theorem pbwBasis_smul_freeTermBasis_sub_mem_span_lt {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (θ : WeylMonomial σ) (u : Term σ m) :
    (universalPbwBasis K σ θ) • freeTermBasis K σ m u -
      freeTermBasis K σ m (termMulMon θ u) ∈ Submodule.span K ((freeTermBasis K σ m) ''
        {w : Term σ m |
          (∀ i, termBlockOrder part i w ≤ monBlockOrder part i θ + termBlockOrder part i u) ∧
          ∀ j, termLT part j w (termMulMon θ u)}) := by
  refine Submodule.span_mono ?_ (pbwBasis_smul_freeTermBasis_sub_mem_span part θ u)
  rintro _ ⟨w, ⟨_, hblock, htot⟩, rfl⟩
  refine ⟨w, ⟨hblock, fun j ↦ termLT_of_blockOrder_le_and_totalOrder_lt part j ?_ ?_⟩, rfl⟩
  · simpa [termBlockOrder_termMulMon] using hblock
  · simpa [termTotalOrder_termMulMon] using htot

private lemma pbwBasis_smul_term_expansion {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (θ : WeylMonomial σ) (f : FreeWeyl K σ m) :
    ∃ rem : FreeWeyl K σ m,
      (universalPbwBasis K σ θ) • f =
        (∑ v ∈ termSupport K f, termCoeff K f v • freeTermBasis K σ m (termMulMon θ v)) + rem ∧
      ∀ w ∈ termSupport K rem, ∃ v ∈ termSupport K f,
        (∀ i, termBlockOrder part i w ≤ monBlockOrder part i θ + termBlockOrder part i v) ∧
        ∀ j, termLT part j w (termMulMon θ v) := by
  let P : Term σ m → Set (Term σ m) := fun v ↦
    {w | (∀ i, termBlockOrder part i w ≤ monBlockOrder part i θ + termBlockOrder part i v) ∧
      ∀ j, termLT part j w (termMulMon θ v)}
  let remOf : Term σ m → FreeWeyl K σ m := fun v ↦
    (universalPbwBasis K σ θ) • freeTermBasis K σ m v - freeTermBasis K σ m (termMulMon θ v)
  let rem : FreeWeyl K σ m := ∑ v ∈ termSupport K f, termCoeff K f v • remOf v
  refine ⟨rem, ?_, ?_⟩
  · conv_lhs => rw [← sum_termSupport K f, Finset.smul_sum]
    have hterm : ∀ v ∈ termSupport K f,
        (universalPbwBasis K σ θ) • (termCoeff K f v • freeTermBasis K σ m v) =
          termCoeff K f v • freeTermBasis K σ m (termMulMon θ v) +
            termCoeff K f v • remOf v := fun v _ ↦ by
      rw [smul_comm (universalPbwBasis K σ θ) (termCoeff K f v), ← smul_add]
      congr 1; dsimp only [remOf]; abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  · intro w hw
    have hmem : rem ∈ Submodule.span K ((freeTermBasis K σ m) '' ⋃ v ∈ termSupport K f, P v) :=
      Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _
        (Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem hv))
          (pbwBasis_smul_freeTermBasis_sub_mem_span_lt (K := K) part θ v))
    obtain ⟨v, hv, hP⟩ := Set.mem_iUnion₂.mp
      (termSupport_subset_of_mem_span_freeTermBasis hmem w hw)
    exact ⟨v, hv, hP⟩

private lemma pbwRepr_sum {K σ : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (g : ι → WeylAlgebra K σ) (η : WeylMonomial σ) :
    (universalPbwBasis K σ).repr (∑ x ∈ s, g x) η =
      ∑ x ∈ s, (universalPbwBasis K σ).repr (g x) η := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, map_add, Finsupp.add_apply, ih,
      Finset.sum_insert hx]

/-- Multiplying a nonzero `f : FreeWeyl K σ m` by a PBW basis monomial produces a nonzero element
over any commutative ring `K`. -/
theorem pbwBasis_smul_ne_zero {K σ : Type*} {m : ℕ} [CommRing K] (θ : WeylMonomial σ)
    {f : FreeWeyl K σ m} (hf : f ≠ 0) : (universalPbwBasis K σ θ) • f ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, f i ≠ 0 := not_forall.mp fun h ↦ hf (funext h)
  let b := universalPbwBasis K σ; let r := b.repr (f i); let S := r.support
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty,
      LinearEquiv.map_eq_zero_iff]
    exact hi
  obtain ⟨τ, hτS, hmax⟩ := S.exists_max_image monTotalOrder hS
  intro hzero; have hzi : b θ * f i = 0 := congrFun hzero i
  have hfi : f i = ∑ τ' ∈ S, r τ' • b τ' := by
    simpa [S, r, Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.linearCombination_repr (f i)).symm
  let rem := ∑ τ' ∈ S, r τ' • (b θ * b τ' - b (monMul θ τ'))
  have hmul : b θ * f i = (∑ τ' ∈ S, r τ' • b (monMul θ τ')) + rem := by
    conv_lhs => rw [hfi, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    rw [Algebra.mul_smul_comm, ← smul_add, add_sub_cancel]
  have hrem_mem : rem ∈ Submodule.span K (b ''
      {η : WeylMonomial σ | monTotalOrder η < monTotalOrder θ + monTotalOrder τ}) := by
    refine Submodule.sum_mem _ fun τ' hτ' ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.span_mono ?_ (pbwBasis_mul_sub_monMul_mem_span_divides (K := K) θ τ')
    rintro _ ⟨η, ⟨_, hηlt⟩, rfl⟩; refine ⟨η, ?_, rfl⟩
    change monTotalOrder η < monTotalOrder θ + monTotalOrder τ
    rw [monTotalOrder_monMul] at hηlt; have := hmax τ' hτ'; omega
  have hrem_repr : b.repr rem (monMul θ τ) = 0 := by
    refine Submodule.span_induction (p := fun w _ ↦ b.repr w (monMul θ τ) = 0)
      ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun c _ _ hx ↦ by simp [hx]) hrem_mem
    rintro _ ⟨η, hη, rfl⟩; rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro heq; change monTotalOrder η < monTotalOrder θ + monTotalOrder τ at hη
    rw [← heq, monTotalOrder_monMul] at hη; exact lt_irrefl _ hη
  have hlead_repr : b.repr (∑ τ' ∈ S, r τ' • b (monMul θ τ')) (monMul θ τ) = r τ := by
    rw [pbwRepr_sum, Finset.sum_eq_single τ]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro τ' _ hne
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (fun h ↦ hne ((monMul_left_inj θ τ' τ).mp h.symm)), smul_zero]
    · intro habs; exact absurd hτS habs
  have h0 := congrArg (fun w ↦ b.repr w (monMul θ τ)) hzi
  rw [map_zero, Finsupp.zero_apply, hmul, map_add, Finsupp.add_apply, hlead_repr, hrem_repr,
    add_zero] at h0
  exact Finsupp.mem_support_iff.mp hτS h0

/-- Support, `<_j`-upper-bound, and global block-order bounds for `(universalPbwBasis K σ θ) • f`.
-/
theorem termSupport_pbwBasis_smul_bound {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) (θ : WeylMonomial σ)
    {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    ∀ w ∈ termSupport K ((universalPbwBasis K σ θ) • f),
      (termLT part j w (termMulMon θ (leader K part j hf)) ∨
        w = termMulMon θ (leader K part j hf)) ∧
      ∀ i, termBlockOrder part i w ≤
        monBlockOrder part i θ + termBlockOrder part i (leader K part i hf) := by
  obtain ⟨rem, hexp, hrem⟩ := pbwBasis_smul_term_expansion (K := K) part θ f
  intro w hw; rw [hexp] at hw
  rcases mem_termSupport_add_subset K hw with hlead | hremw
  · have hsum_mem : (∑ v ∈ termSupport K f,
        termCoeff K f v • freeTermBasis K σ m (termMulMon θ v)) ∈
        Submodule.span K ((freeTermBasis K σ m) ''
          {u : Term σ m | ∃ v ∈ termSupport K f, u = termMulMon θ v}) :=
      Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨termMulMon θ v, ⟨v, hv, rfl⟩, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := termSupport_subset_of_mem_span_freeTermBasis hsum_mem w hlead
    refine ⟨?_, fun i ↦ ?_⟩
    · rcases termLT_or_eq_leader_of_mem part j hf hv with hlt | heq
      · exact Or.inl (termLT_mul_left part j θ hlt)
      · exact Or.inr (by rw [heq])
    · rw [termBlockOrder_termMulMon]
      exact Nat.add_le_add_left (termBlockOrder_le_leader_of_mem part i hf hv) _
  · obtain ⟨v, hv, hblock, hlt⟩ := hrem w hremw
    refine ⟨Or.inl ?_, fun i ↦ (hblock i).trans
      (Nat.add_le_add_left (termBlockOrder_le_leader_of_mem part i hf hv) _)⟩
    rcases termLT_or_eq_leader_of_mem part j hf hv with hvlt | hveq
    · exact termLT_trans (hlt j) (termLT_mul_left part j θ hvlt)
    · simpa [hveq] using hlt j

/-- Coefficient of `termMulMon θ (leader K part j hf)` in `(universalPbwBasis K σ θ) • f`
equals `leadingCoeff K part j hf`. -/
theorem termCoeff_pbwBasis_smul_leader {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) (θ : WeylMonomial σ)
    {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    termCoeff K ((universalPbwBasis K σ θ) • f) (termMulMon θ (leader K part j hf)) =
      leadingCoeff K part j hf := by
  classical
  obtain ⟨rem, hexp, hrem⟩ := pbwBasis_smul_term_expansion (K := K) part θ f
  let u₀ := leader K part j hf
  have hrem0 : termCoeff K rem (termMulMon θ u₀) = 0 := by
    by_contra hne
    obtain ⟨v, hv, _, hlt⟩ := hrem (termMulMon θ u₀) ((mem_termSupport_iff K).mpr hne)
    rcases termLT_or_eq_leader_of_mem part j hf hv with hvlt | hveq
    · exact termLT_irrefl part j _ (termLT_trans (hlt j) (termLT_mul_left part j θ hvlt))
    · exact termLT_irrefl part j _ (hveq ▸ hlt j)
  rw [hexp, termCoeff_add, hrem0, add_zero, termCoeff_sum, Finset.sum_eq_single u₀]
  · rw [termCoeff_smul, termCoeff_freeTermBasis_self, mul_one, leadingCoeff_def]
  · intro v _ hne
    rw [termCoeff_smul, termCoeff_freeTermBasis]
    have hne' : termMulMon θ v ≠ termMulMon θ (leader K part j hf) := by
      simpa [termMulMon_left_inj] using hne
    split_ifs with h <;> [exact absurd h hne'; exact mul_zero _]
  · intro hnot; exact absurd (leader_mem_termSupport part j hf) hnot

/-- The `j`-th leader of `(universalPbwBasis K σ θ) • f` is `termMulMon θ (leader K part j hf)`.
-/
theorem leader_pbwBasis_smul {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) (θ : WeylMonomial σ) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leader K part j (pbwBasis_smul_ne_zero θ hf) = termMulMon θ (leader K part j hf) := by
  refine eq_leader_of_mem_of_forall _ ?_ fun w hw ↦
    (termSupport_pbwBasis_smul_bound part j θ hf w hw).1
  rw [mem_termSupport_iff, termCoeff_pbwBasis_smul_leader]
  exact leadingCoeff_ne_zero K part j hf
/-- The `j`-th leading coefficient of `(universalPbwBasis K σ θ) • f` equals
`leadingCoeff K part j hf`. -/
theorem leadingCoeff_pbwBasis_smul {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) (θ : WeylMonomial σ)
    {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leadingCoeff K part j (pbwBasis_smul_ne_zero θ hf) = leadingCoeff K part j hf := by
  rw [leadingCoeff_def, leader_pbwBasis_smul, termCoeff_pbwBasis_smul_leader]

/-- Coefficient of a Weyl monomial `θ` in `D : WeylAlgebra K σ`. -/
noncomputable def weylCoeff (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ)
    (θ : WeylMonomial σ) : K := (universalPbwBasis K σ).repr D θ
/-- Definitional formula for `weylCoeff`. -/
theorem weylCoeff_def (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ)
    (θ : WeylMonomial σ) : weylCoeff K D θ = (universalPbwBasis K σ).repr D θ := by rfl

/-- PBW monomial support of `D : WeylAlgebra K σ`. -/
noncomputable def weylSupport (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ) :
    Finset (WeylMonomial σ) := ((universalPbwBasis K σ).repr D).support
/-- Definitional formula for `weylSupport`. -/
theorem weylSupport_def (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ) :
    weylSupport K D = ((universalPbwBasis K σ).repr D).support := by rfl
/-- Membership characterization for `weylSupport`. -/
@[simp, grind =] theorem mem_weylSupport_iff (K : Type*) [CommRing K] {σ : Type*}
    {D : WeylAlgebra K σ} {θ : WeylMonomial σ} :
    θ ∈ weylSupport K D ↔ weylCoeff K D θ ≠ 0 := by simp [weylSupport_def, weylCoeff_def]
/-- `weylSupport K D = ∅ ↔ D = 0`. -/
theorem weylSupport_eq_empty_iff (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ) :
    weylSupport K D = ∅ ↔ D = 0 := by simp [weylSupport_def]
/-- `(weylSupport K D).Nonempty ↔ D ≠ 0`. -/
theorem weylSupport_nonempty_iff (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ) :
    (weylSupport K D).Nonempty ↔ D ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, weylSupport_eq_empty_iff]
/-- Expansion of `D : WeylAlgebra K σ` over `weylSupport K D`. -/
theorem sum_weylSupport (K : Type*) [CommRing K] {σ : Type*} (D : WeylAlgebra K σ) :
    ∑ θ ∈ weylSupport K D, weylCoeff K D θ • universalPbwBasis K σ θ = D := by
  simpa [weylSupport_def, weylCoeff_def, Finsupp.linearCombination_apply, Finsupp.sum] using
    (universalPbwBasis K σ).linearCombination_repr D
/-- Existence of a `<_j`-maximum monomial in `weylSupport K D` when `D ≠ 0`. -/
theorem exists_max_weylSupport {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) :
    ∃ θ ∈ weylSupport K D, ∀ τ ∈ weylSupport K D, monLT part j τ θ ∨ τ = θ :=
  finset_exists_max_of_sto (monLT part j) (fun _ _ _ ↦ monLT_trans)
    (monLT_trichotomous part j) (weylSupport K D) ((weylSupport_nonempty_iff K D).mpr hD)

/-- The `j`-th leading monomial of a nonzero operator `D : WeylAlgebra K σ`. -/
noncomputable def weylLeader (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) :
    WeylMonomial σ :=
  Classical.choose (exists_max_weylSupport (K := K) part j hD)
/-- Definitional formula for `weylLeader`. -/
theorem weylLeader_def (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) :
    weylLeader K part j hD =
      Classical.choose (exists_max_weylSupport (K := K) part j hD) := by rfl
/-- `weylLeader K part j hD` lies in `weylSupport K D`. -/
theorem weylLeader_mem_weylSupport {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) :
    weylLeader K part j hD ∈ weylSupport K D :=
  (Classical.choose_spec (exists_max_weylSupport (K := K) part j hD)).1
/-- Every monomial in `weylSupport K D` is `≤_j weylLeader K part j hD`. -/
theorem monLT_or_eq_weylLeader_of_mem {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0)
    {τ : WeylMonomial σ} (hτ : τ ∈ weylSupport K D) :
    monLT part j τ (weylLeader K part j hD) ∨ τ = weylLeader K part j hD :=
  (Classical.choose_spec (exists_max_weylSupport (K := K) part j hD)).2 τ hτ
/-- Every monomial in `weylSupport K D` has `j`-th block order at most `weylLeader`. -/
theorem monBlockOrder_le_weylLeader_of_mem {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0)
    {τ : WeylMonomial σ} (hτ : τ ∈ weylSupport K D) :
    monBlockOrder part j τ ≤ monBlockOrder part j (weylLeader K part j hD) := by
  rcases monLT_or_eq_weylLeader_of_mem part j hD hτ with h | h
  · exact monBlockOrder_le_of_monLT h
  · simp [h]

/-- The `j`-th leading coefficient of a nonzero operator `D : WeylAlgebra K σ`. -/
noncomputable def weylLeadingCoeff (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) : K :=
  weylCoeff K D (weylLeader K part j hD)
/-- Definitional formula for `weylLeadingCoeff`. -/
theorem weylLeadingCoeff_def (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) :
    weylLeadingCoeff K part j hD = weylCoeff K D (weylLeader K part j hD) := by rfl
/-- `weylLeadingCoeff K part j hD` is nonzero. -/
theorem weylLeadingCoeff_ne_zero (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p) {D : WeylAlgebra K σ} (hD : D ≠ 0) :
    weylLeadingCoeff K part j hD ≠ 0 :=
  (mem_weylSupport_iff K).mp (weylLeader_mem_weylSupport part j hD)

private lemma weyl_smul_expansion {K σ : Type*} {m : ℕ} [CommRing K]
    (D : WeylAlgebra K σ) (f : FreeWeyl K σ m) :
    D • f = ∑ θ ∈ weylSupport K D, weylCoeff K D θ • ((universalPbwBasis K σ θ) • f) := by
  conv_lhs => rw [← sum_weylSupport K D, Finset.sum_smul]
  exact Finset.sum_congr rfl fun θ _ ↦ smul_assoc _ _ _

/-- Over a commutative domain `K`, acting on nonzero `f` by nonzero `D` gives a nonzero element.
-/
theorem weyl_smul_ne_zero {K σ : Type*} {m : ℕ} [CommRing K] [IsDomain K]
    {D : WeylAlgebra K σ} (hD : D ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) : D • f ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin m, f i ≠ 0 := not_forall.mp fun h ↦ hf (funext h)
  intro hzero; exact absurd (mul_eq_zero.mp (congrFun hzero i)) (not_or.mpr ⟨hD, hi⟩)

/-- Support, `<_j`-upper-bound, and global block-order bounds for `D • f` (`hD : D ≠ 0`,
`hf : f ≠ 0`). -/
theorem termSupport_weyl_smul_bound {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    {D : WeylAlgebra K σ} (hD : D ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    ∀ w ∈ termSupport K (D • f),
      (termLT part j w (termMulMon (weylLeader K part j hD) (leader K part j hf)) ∨
        w = termMulMon (weylLeader K part j hD) (leader K part j hf)) ∧
      ∀ i, termBlockOrder part i w ≤
        monBlockOrder part i (weylLeader K part i hD) +
          termBlockOrder part i (leader K part i hf) := by
  classical
  let P : Set (Term σ m) := {w |
    (termLT part j w (termMulMon (weylLeader K part j hD) (leader K part j hf)) ∨
      w = termMulMon (weylLeader K part j hD) (leader K part j hf)) ∧
    ∀ i, termBlockOrder part i w ≤
      monBlockOrder part i (weylLeader K part i hD) + termBlockOrder part i (leader K part i hf)}
  have hmem : D • f ∈ Submodule.span K ((freeTermBasis K σ m) '' P) := by
    rw [weyl_smul_expansion D f]; refine Submodule.sum_mem _ fun θ hθ ↦ Submodule.smul_mem _ _ ?_
    rw [← sum_termSupport K ((universalPbwBasis K σ θ) • f)]
    refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨h1, h2⟩ := termSupport_pbwBasis_smul_bound part j θ hf w hw
    refine ⟨w, ⟨?_, fun i ↦ (h2 i).trans
      (Nat.add_le_add_right (monBlockOrder_le_weylLeader_of_mem part i hD hθ) _)⟩, rfl⟩
    rcases monLT_or_eq_weylLeader_of_mem part j hD hθ with hθlt | hθeq
    · have hright := termLT_mul_right part j (leader K part j hf) hθlt
      rcases h1 with hwlt | hweq <;> [exact Or.inl (termLT_trans hwlt hright);
        exact Or.inl (hweq ▸ hright)]
    · rwa [hθeq] at h1
  exact termSupport_subset_of_mem_span_freeTermBasis hmem

/-- Coefficient of `termMulMon (weylLeader K part j hD) (leader K part j hf)` in `D • f` equals
`weylLeadingCoeff K part j hD * leadingCoeff K part j hf`. -/
theorem termCoeff_weyl_smul_leader {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    {D : WeylAlgebra K σ} (hD : D ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    termCoeff K (D • f) (termMulMon (weylLeader K part j hD) (leader K part j hf)) =
      weylLeadingCoeff K part j hD * leadingCoeff K part j hf := by
  let θ₀ := weylLeader K part j hD; let u₀ := leader K part j hf; let w₀ := termMulMon θ₀ u₀
  rw [weyl_smul_expansion D f, termCoeff_sum, Finset.sum_eq_single θ₀]
  · rw [termCoeff_smul, termCoeff_pbwBasis_smul_leader, weylLeadingCoeff_def]
  · intro θ hθ hne
    have h0 : termCoeff K ((universalPbwBasis K σ θ) • f) w₀ = 0 := by
      by_contra hcw
      have hbd :=
        (termSupport_pbwBasis_smul_bound part j θ hf w₀ ((mem_termSupport_iff K).mpr hcw)).1
      rcases monLT_or_eq_weylLeader_of_mem part j hD hθ with hθlt | hθeq
      · have hright : termLT part j (termMulMon θ (leader K part j hf)) w₀ :=
          termLT_mul_right part j (leader K part j hf) hθlt
        rcases hbd with hlt | heq
        · exact termLT_irrefl part j w₀ (termLT_trans hlt hright)
        · exact termLT_irrefl part j w₀ (heq ▸ hright)
      · exact hne hθeq
    rw [termCoeff_smul, h0, mul_zero]
  · intro hnot; exact absurd (weylLeader_mem_weylSupport part j hD) hnot

/-- **Weyl action leader (`main.tex`)**: over a commutative domain `K`, the `j`-th leader of
`D • f` is `termMulMon (weylLeader K part j hD) (leader K part j hf)`. -/
theorem weyl_smul_leader {K σ : Type*} {p m : ℕ} [CommRing K] [IsDomain K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    {D : WeylAlgebra K σ} (hD : D ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leader K part j (weyl_smul_ne_zero hD hf) =
      termMulMon (weylLeader K part j hD) (leader K part j hf) := by
  refine eq_leader_of_mem_of_forall _ ?_ fun w hw ↦
    (termSupport_weyl_smul_bound part j hD hf w hw).1
  rw [mem_termSupport_iff, termCoeff_weyl_smul_leader]
  exact mul_ne_zero (weylLeadingCoeff_ne_zero K part j hD) (leadingCoeff_ne_zero K part j hf)
/-- The `j`-th leading coefficient of `D • f` equals the product of leading coefficients. -/
theorem weyl_smul_leadingCoeff {K σ : Type*} {p m : ℕ} [CommRing K] [IsDomain K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (j : Fin p)
    {D : WeylAlgebra K σ} (hD : D ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    leadingCoeff K part j (weyl_smul_ne_zero hD hf) =
      weylLeadingCoeff K part j hD * leadingCoeff K part j hf := by
  rw [leadingCoeff_def, weyl_smul_leader, termCoeff_weyl_smul_leader]

/-- Multi-filtration support bound: if `D ∈ weylMultiFilt K part (Nat.cast ∘ r)` and every term
of `f` has `ord_j ≤ s j`, then every term of `D • f` has `ord_j ≤ r j + s j`. -/
theorem termSupport_smul_weyl_of_mem_weylMultiFilt {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) {r s : Fin p → ℕ} {D : WeylAlgebra K σ}
    (hD : D ∈ weylMultiFilt K part (Nat.cast ∘ r)) {f : FreeWeyl K σ m}
    (hf : ∀ v ∈ termSupport K f, ∀ j, termBlockOrder part j v ≤ s j) :
    ∀ w ∈ termSupport K (D • f), ∀ j, termBlockOrder part j w ≤ r j + s j := by
  classical
  have hDrep := (mem_weylMultiFilt_iff_repr (fun j ↦ Int.natCast_nonneg (r j))).mp hD
  let P : Set (Term σ m) := {w | ∀ j, termBlockOrder part j w ≤ r j + s j}
  have hmem : D • f ∈ Submodule.span K ((freeTermBasis K σ m) '' P) := by
    rw [weyl_smul_expansion D f]; refine Submodule.sum_mem _ fun θ hθ ↦ Submodule.smul_mem _ _ ?_
    have hθle : ∀ j, monBlockOrder part j θ ≤ r j := fun j ↦ by simpa using hDrep θ hθ j
    rw [← sum_termSupport K f, Finset.smul_sum]; refine Submodule.sum_mem _ fun v hv ↦ ?_
    rw [smul_comm (universalPbwBasis K σ θ) (termCoeff K f v)]; refine Submodule.smul_mem _ _ ?_
    have hlead : freeTermBasis K σ m (termMulMon θ v) ∈
        Submodule.span K ((freeTermBasis K σ m) '' P) :=
      Submodule.subset_span ⟨termMulMon θ v, fun j ↦ by
        rw [termBlockOrder_termMulMon]; exact Nat.add_le_add (hθle j) (hf v hv j), rfl⟩
    have hrem : (universalPbwBasis K σ θ) • freeTermBasis K σ m v -
        freeTermBasis K σ m (termMulMon θ v) ∈ Submodule.span K ((freeTermBasis K σ m) '' P) :=
      Submodule.span_mono (by rintro _ ⟨w, ⟨_, hb, _⟩, rfl⟩; exact ⟨w, fun j ↦
          (hb j).trans (Nat.add_le_add (hθle j) (hf v hv j)), rfl⟩)
        (pbwBasis_smul_freeTermBasis_sub_mem_span (K := K) part θ v)
    simpa using Submodule.add_mem _ hrem hlead
  exact termSupport_subset_of_mem_span_freeTermBasis hmem
/-- Coefficient vanishing form of `termSupport_smul_weyl_of_mem_weylMultiFilt`:
if `D ∈ weylMultiFilt K part (Nat.cast ∘ r)` and `∀ v ∈ termSupport K f, ∀ j, ord_j v ≤ s j`,
then any term `w` with `r j + s j < ord_j w` for some `j` has coefficient `0` in `D • f`. -/
theorem termCoeff_smul_weyl_of_mem_weylMultiFilt {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) {r s : Fin p → ℕ} {D : WeylAlgebra K σ}
    (hD : D ∈ weylMultiFilt K part (Nat.cast ∘ r)) {f : FreeWeyl K σ m}
    (hf : ∀ v ∈ termSupport K f, ∀ j, termBlockOrder part j v ≤ s j)
    {w : Term σ m} (hw : ∃ j, r j + s j < termBlockOrder part j w) :
    termCoeff K (D • f) w = 0 := by
  by_contra hc; obtain ⟨j, hj⟩ := hw
  have hle := termSupport_smul_weyl_of_mem_weylMultiFilt part hD hf w
    ((mem_termSupport_iff K).mpr hc) j
  omega

end TermOrdersAndLeaders

section MultiReductionAndGrobnerBasis

/-- **Definition 3.3 (`main.tex:315–318`)**: `f` is `(<_k, <_{i_1}, …, <_{i_r})`-reduced with
respect to `g` (where `S = {i_1, …, i_r}`) if `f` contains no multiple `w = θ u_g^{(k)}` of
`u_g^{(k)}` satisfying `ord_i(θ u_g^{(i)}) ≤ ord_i(u_f^{(i)})` for all `i ∈ S`. -/
def IsMultiReducedFor (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f g : FreeWeyl K σ m) : Prop :=
  ∀ (hg : g ≠ 0) (hf : f ≠ 0), ∀ w ∈ termSupport K f, termDivides (leader K part k hg) w →
    ∃ i ∈ S, termBlockOrder part i (leader K part i hf) <
      monBlockOrder part i (termQuo w (leader K part k hg)) +
        termBlockOrder part i (leader K part i hg)
/-- Definitional formula for `IsMultiReducedFor`. -/
theorem isMultiReducedFor_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f g : FreeWeyl K σ m) :
    IsMultiReducedFor K part k S f g =
      (∀ (hg : g ≠ 0) (hf : f ≠ 0), ∀ w ∈ termSupport K f, termDivides (leader K part k hg) w →
        ∃ i ∈ S, termBlockOrder part i (leader K part i hf) <
          monBlockOrder part i (termQuo w (leader K part k hg)) +
            termBlockOrder part i (leader K part i hg)) := by rfl
/-- Unfolding equivalence for `IsMultiReducedFor`. -/
@[simp, grind =] theorem isMultiReducedFor_iff (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f g : FreeWeyl K σ m) :
    IsMultiReducedFor K part k S f g ↔
      ∀ (hg : g ≠ 0) (hf : f ≠ 0), ∀ w ∈ termSupport K f, termDivides (leader K part k hg) w →
        ∃ i ∈ S, termBlockOrder part i (leader K part i hf) <
          monBlockOrder part i (termQuo w (leader K part k hg)) +
            termBlockOrder part i (leader K part i hg) := by rfl

/-- `0` is multi-reduced with respect to every `g`. -/
theorem isMultiReducedFor_zero_left (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (g : FreeWeyl K σ m) : IsMultiReducedFor K part k S 0 g :=
  fun _ hf ↦ absurd rfl hf

/-- Every `f` is multi-reduced with respect to `0`. -/
theorem isMultiReducedFor_zero_right (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f : FreeWeyl K σ m) : IsMultiReducedFor K part k S f 0 :=
  fun hg ↦ absurd rfl hg

/-- Multiplicative-form characterization of `IsMultiReducedFor` (`main.tex:316`). -/
theorem isMultiReducedFor_iff_not_exists_termMulMon (K : Type*) {σ : Type*} {p m : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p)
    (S : Finset (Fin p)) (f g : FreeWeyl K σ m) :
    IsMultiReducedFor K part k S f g ↔
      ∀ (hg : g ≠ 0) (hf : f ≠ 0) (θ : WeylMonomial σ),
        termMulMon θ (leader K part k hg) ∈ termSupport K f →
        ∃ i ∈ S, termBlockOrder part i (leader K part i hf) <
          monBlockOrder part i θ + termBlockOrder part i (leader K part i hg) := by
  constructor
  · intro hred hg hf θ hmem
    simpa [termQuo_termMulMon] using
      hred hg hf (termMulMon θ (leader K part k hg)) hmem (termDivides_termMulMon θ _)
  · intro hnot hg hf w hw hdiv
    obtain ⟨θ, rfl⟩ := termDivides_iff_exists_termMulMon.mp hdiv
    simpa [termQuo_termMulMon] using hnot hg hf θ hw

/-- If `u_g^{(k)} | u_f^{(k)}` and `ord_i((u_f^{(k)} / u_g^{(k)}) u_g^{(i)}) ≤ ord_i(u_f^{(i)})`
for all `i ∈ S`, then `f` is not reduced with respect to `g`. -/
theorem not_isMultiReducedFor_of_leader_reducible {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] {part : σ → Fin p} {k : Fin p} {S : Finset (Fin p)}
    {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdiv : termDivides (leader K part k hg) (leader K part k hf))
    (hord : ∀ i ∈ S,
      monBlockOrder part i (termQuo (leader K part k hf) (leader K part k hg)) +
        termBlockOrder part i (leader K part i hg) ≤ termBlockOrder part i (leader K part i hf)) :
    ¬ IsMultiReducedFor K part k S f g := fun hred ↦ by
  obtain ⟨i, hiS, hlt⟩ := hred hg hf (leader K part k hf) (leader_mem_termSupport part k hf) hdiv
  exact (hord i hiS).not_gt hlt

/-- **Definition 3.3 (`main.tex:317–318`)**: `f` is `(<_k, <_{i_1}, …, <_{i_r})`-reduced with
respect to `G : Set (FreeWeyl K σ m)` iff it is reduced with respect to every `g ∈ G`. -/
def IsMultiReducedSet (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f : FreeWeyl K σ m) (G : Set (FreeWeyl K σ m)) : Prop :=
  ∀ g ∈ G, IsMultiReducedFor K part k S f g
/-- Definitional formula for `IsMultiReducedSet`. -/
theorem isMultiReducedSet_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f : FreeWeyl K σ m) (G : Set (FreeWeyl K σ m)) :
    IsMultiReducedSet K part k S f G = (∀ g ∈ G, IsMultiReducedFor K part k S f g) := by rfl
/-- Unfolding equivalence for `IsMultiReducedSet`. -/
@[simp, grind =] theorem isMultiReducedSet_iff (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f : FreeWeyl K σ m) (G : Set (FreeWeyl K σ m)) :
    IsMultiReducedSet K part k S f G ↔ ∀ g ∈ G, IsMultiReducedFor K part k S f g := by rfl

/-- `0` is multi-reduced with respect to any set `G`. -/
theorem isMultiReducedSet_zero (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (G : Set (FreeWeyl K σ m)) : IsMultiReducedSet K part k S 0 G :=
  fun g _ ↦ isMultiReducedFor_zero_left K part k S g

/-- `ord_i(u_f^{(0)}) ≤ ord_i(u_f^{(i)})` for every `i : Fin p` and `f ≠ 0`. -/
theorem termBlockOrder_leader_zero_le {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) (i : Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    termBlockOrder part i (leader K part 0 hf) ≤ termBlockOrder part i (leader K part i hf) :=
  termBlockOrder_leader_le part i 0 hf

/-- Excess block-order exponent `d_i(f) = ord_i(u_f^{(i)}) - ord_i(u_f^{(0)})`
(`main.tex:322`). -/
noncomputable def dCoeff (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0)
    (i : Fin p) : ℕ :=
  termBlockOrder part i (leader K part i hf) - termBlockOrder part i (leader K part 0 hf)
/-- Definitional formula for `dCoeff`. -/
theorem dCoeff_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) (i : Fin p) :
    dCoeff K part hf i = termBlockOrder part i (leader K part i hf) -
      termBlockOrder part i (leader K part 0 hf) := by rfl
/-- At `i = 0`, `dCoeff K part hf 0 = 0`. -/
@[simp, grind =] theorem dCoeff_zero (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    dCoeff K part hf 0 = 0 := by simp [dCoeff_def]
/-- Exact sum `dCoeff K part hf i + ord_i(u_f^{(0)}) = ord_i(u_f^{(i)})`. -/
theorem dCoeff_add_leader_zero {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0)
    (i : Fin p) :
    dCoeff K part hf i + termBlockOrder part i (leader K part 0 hf) =
      termBlockOrder part i (leader K part i hf) :=
  Nat.sub_add_cancel (termBlockOrder_leader_zero_le part i hf)

/-- Augmented terms `Γ e` encoding `θ z_1^{k_1} … z_{p-1}^{k_{p-1}} e_i` (`main.tex:320–321`).
-/
abbrev GammaTerm (σ : Type*) (p m : ℕ) : Type _ := WeylMonomial σ × (Fin p → ℕ) × Fin m

/-- Divisibility on `GammaTerm σ p m` (`main.tex:321`). -/
def gammaDivides {σ : Type*} {p m : ℕ} (t₁ t₂ : GammaTerm σ p m) : Prop :=
  monDivides t₁.1 t₂.1 ∧ t₁.2.1 ≤ t₂.2.1 ∧ t₁.2.2 = t₂.2.2
/-- Definitional formula for `gammaDivides`. -/
theorem gammaDivides_def {σ : Type*} {p m : ℕ} (t₁ t₂ : GammaTerm σ p m) :
    gammaDivides t₁ t₂ = (monDivides t₁.1 t₂.1 ∧ t₁.2.1 ≤ t₂.2.1 ∧ t₁.2.2 = t₂.2.2) := by rfl
/-- Unfolding equivalence for `gammaDivides`. -/
@[simp, grind =] theorem gammaDivides_iff {σ : Type*} {p m : ℕ} (t₁ t₂ : GammaTerm σ p m) :
    gammaDivides t₁ t₂ ↔ monDivides t₁.1 t₂.1 ∧ t₁.2.1 ≤ t₂.2.1 ∧ t₁.2.2 = t₂.2.2 := by rfl

/-- Reflexivity of `gammaDivides`. -/
theorem gammaDivides_refl {σ : Type*} {p m : ℕ} (t : GammaTerm σ p m) : gammaDivides t t :=
  ⟨monDivides_refl t.1, le_rfl, rfl⟩
/-- Transitivity of `gammaDivides`. -/
theorem gammaDivides_trans {σ : Type*} {p m : ℕ} {t₁ t₂ t₃ : GammaTerm σ p m}
    (h₁₂ : gammaDivides t₁ t₂) (h₂₃ : gammaDivides t₂ t₃) : gammaDivides t₁ t₃ :=
  ⟨monDivides_trans h₁₂.1 h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩
/-- Antisymmetry of `gammaDivides`. -/
theorem gammaDivides_antisymm {σ : Type*} {p m : ℕ} {t₁ t₂ : GammaTerm σ p m}
    (h₁₂ : gammaDivides t₁ t₂) (h₂₁ : gammaDivides t₂ t₁) : t₁ = t₂ :=
  Prod.ext (monDivides_antisymm h₁₂.1 h₂₁.1) (Prod.ext (le_antisymm h₁₂.2.1 h₂₁.2.1) h₁₂.2.2)

/-- The Dickson embedding `ρ : E \ {0} → Γ e` (`main.tex:322–323`). -/
noncomputable def rhoMap (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    GammaTerm σ p m :=
  ((leader K part 0 hf).1, dCoeff K part hf, (leader K part 0 hf).2)
/-- Definitional formula for `rhoMap`. -/
theorem rhoMap_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    rhoMap K part hf =
      ((leader K part 0 hf).1, dCoeff K part hf, (leader K part 0 hf).2) := by rfl
/-- Monomial coordinate of `rhoMap`. -/
@[simp, grind =] theorem rhoMap_fst (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m} (hf : f ≠ 0) :
    (rhoMap K part hf).1 = (leader K part 0 hf).1 := by rfl
/-- Excess-degree vector coordinate of `rhoMap`. -/
@[simp, grind =] theorem rhoMap_snd_fst (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m}
    (hf : f ≠ 0) : (rhoMap K part hf).2.1 = dCoeff K part hf := by rfl
/-- Generator-index coordinate of `rhoMap`. -/
@[simp, grind =] theorem rhoMap_snd_snd (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f : FreeWeyl K σ m}
    (hf : f ≠ 0) : (rhoMap K part hf).2.2 = (leader K part 0 hf).2 := by rfl

/-- **Remark 3.5 (`main.tex:327–328`)**: `gammaDivides (rhoMap K part hg) (rhoMap K part hf)`
iff `u_g^{(0)} | u_f^{(0)}` and `ord_i((u_f^{(0)} / u_g^{(0)}) u_g^{(i)}) ≤ ord_i(u_f^{(i)})`
for all `i ≠ 0`. -/
theorem gammaDivides_rhoMap_iff {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {f g : FreeWeyl K σ m} (hf : f ≠ 0)
    (hg : g ≠ 0) :
    gammaDivides (rhoMap K part hg) (rhoMap K part hf) ↔
      termDivides (leader K part 0 hg) (leader K part 0 hf) ∧
      ∀ i : Fin p, i ≠ 0 →
        monBlockOrder part i (termQuo (leader K part 0 hf) (leader K part 0 hg)) +
          termBlockOrder part i (leader K part i hg) ≤
          termBlockOrder part i (leader K part i hf) := by
  rw [gammaDivides_iff, rhoMap_fst, rhoMap_fst, rhoMap_snd_fst, rhoMap_snd_fst,
    rhoMap_snd_snd, rhoMap_snd_snd, termDivides_iff]
  constructor
  · rintro ⟨hm, hd, he⟩
    have hdiv : termDivides (leader K part 0 hg) (leader K part 0 hf) := ⟨he, hm⟩
    refine ⟨hdiv, fun i _ ↦ ?_⟩
    have hq := termBlockOrder_termQuo part i hdiv
    have hdg := dCoeff_add_leader_zero part hg i
    have hdf := dCoeff_add_leader_zero part hf i
    have hdi : dCoeff K part hg i ≤ dCoeff K part hf i := hd i
    omega
  · rintro ⟨⟨he, hm⟩, hord⟩
    have hdiv : termDivides (leader K part 0 hg) (leader K part 0 hf) := ⟨he, hm⟩
    refine ⟨hm, fun i ↦ ?_, he⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · have hq := termBlockOrder_termQuo part i hdiv
      have hdg := dCoeff_add_leader_zero part hg i
      have hdf := dCoeff_add_leader_zero part hf i
      have hi := hord i hi0
      change dCoeff K part hg i ≤ dCoeff K part hf i; omega

/-- `gammaDivides (rhoMap K part hg) (rhoMap K part hf)` implies `f` is not
`(<_0, …, <_{p-1})`-reduced with respect to `g` (`main.tex:327`). -/
theorem not_isMultiReducedFor_of_gammaDivides_rhoMap {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] {part : σ → Fin p} {f g : FreeWeyl K σ m}
    (hf : f ≠ 0) (hg : g ≠ 0) (h : gammaDivides (rhoMap K part hg) (rhoMap K part hf)) :
    ¬ IsMultiReducedFor K part 0 (Finset.univ.erase 0) f g := by
  obtain ⟨hdiv, hord⟩ := (gammaDivides_rhoMap_iff part hf hg).mp h
  exact not_isMultiReducedFor_of_leader_reducible hf hg hdiv fun i hi ↦
    hord i (Finset.mem_erase.mp hi).1

/-- Generalized Gröbner basis predicate with respect to primary order `<_k` and side constraints
`S` (`main.tex:398–404`). -/
def IsMultiGrobnerBasisFrom (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) : Prop :=
  (G : Set (FreeWeyl K σ m)) ⊆ N ∧ (∀ g ∈ G, g ≠ 0) ∧
    ∀ (f : FreeWeyl K σ m) (hf : f ≠ 0), f ∈ N →
      ∃ g ∈ G, ∃ (hg : g ≠ 0),
        termDivides (leader K part k hg) (leader K part k hf) ∧
        ∀ i ∈ S, monBlockOrder part i (termQuo (leader K part k hf) (leader K part k hg)) +
          termBlockOrder part i (leader K part i hg) ≤
          termBlockOrder part i (leader K part i hf)
/-- Definitional formula for `IsMultiGrobnerBasisFrom`. -/
theorem isMultiGrobnerBasisFrom_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) :
    IsMultiGrobnerBasisFrom K part k S N G =
      ((G : Set (FreeWeyl K σ m)) ⊆ N ∧ (∀ g ∈ G, g ≠ 0) ∧
        ∀ (f : FreeWeyl K σ m) (hf : f ≠ 0), f ∈ N →
          ∃ g ∈ G, ∃ (hg : g ≠ 0),
            termDivides (leader K part k hg) (leader K part k hf) ∧
            ∀ i ∈ S, monBlockOrder part i (termQuo (leader K part k hf) (leader K part k hg)) +
              termBlockOrder part i (leader K part i hg) ≤
              termBlockOrder part i (leader K part i hf)) := by rfl
/-- Unfolding equivalence for `IsMultiGrobnerBasisFrom`. -/
@[simp, grind =] theorem isMultiGrobnerBasisFrom_iff (K : Type*) {σ : Type*} {p m : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p)
    (S : Finset (Fin p)) (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m))
    (G : Finset (FreeWeyl K σ m)) :
    IsMultiGrobnerBasisFrom K part k S N G ↔
      (G : Set (FreeWeyl K σ m)) ⊆ N ∧ (∀ g ∈ G, g ≠ 0) ∧
        ∀ (f : FreeWeyl K σ m) (hf : f ≠ 0), f ∈ N →
          ∃ g ∈ G, ∃ (hg : g ≠ 0),
            termDivides (leader K part k hg) (leader K part k hf) ∧
            ∀ i ∈ S, monBlockOrder part i (termQuo (leader K part k hf) (leader K part k hg)) +
              termBlockOrder part i (leader K part i hg) ≤
              termBlockOrder part i (leader K part i hf) := by rfl

/-- **Definition 3.4 (`main.tex:324–326`)**: `G` is a generalized Gröbner basis of `N` with
respect to `(<_0, …, <_{p-1})` iff `G ⊆ N` consists of nonzero elements and for every nonzero
`f ∈ N` there exists `g ∈ G` with `gammaDivides (rhoMap K part hg) (rhoMap K part hf)`. -/
def IsMultiGrobnerBasis (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) : Prop :=
  (G : Set (FreeWeyl K σ m)) ⊆ N ∧ (∀ g ∈ G, g ≠ 0) ∧
    ∀ (f : FreeWeyl K σ m) (hf : f ≠ 0), f ∈ N →
      ∃ g ∈ G, ∃ (hg : g ≠ 0), gammaDivides (rhoMap K part hg) (rhoMap K part hf)
/-- Definitional formula for `IsMultiGrobnerBasis`. -/
theorem isMultiGrobnerBasis_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) :
    IsMultiGrobnerBasis K part N G =
      ((G : Set (FreeWeyl K σ m)) ⊆ N ∧ (∀ g ∈ G, g ≠ 0) ∧
        ∀ (f : FreeWeyl K σ m) (hf : f ≠ 0), f ∈ N →
          ∃ g ∈ G, ∃ (hg : g ≠ 0), gammaDivides (rhoMap K part hg) (rhoMap K part hf)) := by rfl
/-- Unfolding equivalence for `IsMultiGrobnerBasis`. -/
@[simp, grind =] theorem isMultiGrobnerBasis_iff (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) :
    IsMultiGrobnerBasis K part N G ↔
      (G : Set (FreeWeyl K σ m)) ⊆ N ∧ (∀ g ∈ G, g ≠ 0) ∧
        ∀ (f : FreeWeyl K σ m) (hf : f ≠ 0), f ∈ N →
          ∃ g ∈ G, ∃ (hg : g ≠ 0), gammaDivides (rhoMap K part hg) (rhoMap K part hf) := by rfl

/-- Equivalence between `IsMultiGrobnerBasis` and `IsMultiGrobnerBasisFrom` at `k = 0`,
`S = Finset.univ.erase 0`. -/
theorem isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero (K : Type*) {σ : Type*} {p m : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) :
    IsMultiGrobnerBasis K part N G ↔
      IsMultiGrobnerBasisFrom K part 0 (Finset.univ.erase 0) N G := by
  simp only [isMultiGrobnerBasis_iff, isMultiGrobnerBasisFrom_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun f ↦ forall_congr' fun hf ↦ forall_congr' fun _ ↦
      exists_congr fun g ↦ and_congr_right fun _ ↦ exists_congr fun hg ↦ ?_
  rw [gammaDivides_rhoMap_iff part hf hg]; simp [Finset.mem_erase]

/-- Equivalence between `IsMultiGrobnerBasis` and `IsMultiGrobnerBasisFrom` at `k = 0`,
`S = Finset.univ`. -/
theorem isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_univ (K : Type*) {σ : Type*} {p m : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m)) :
    IsMultiGrobnerBasis K part N G ↔ IsMultiGrobnerBasisFrom K part 0 Finset.univ N G := by
  rw [isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero]
  simp only [isMultiGrobnerBasisFrom_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun f ↦ forall_congr' fun hf ↦ forall_congr' fun _ ↦
      exists_congr fun g ↦ and_congr_right fun _ ↦ exists_congr fun hg ↦
        and_congr_right fun hdiv ↦ ?_
  constructor
  · intro h i _
    rcases eq_or_ne i 0 with rfl | hi0
    · exact le_of_eq (termBlockOrder_termQuo part 0 hdiv)
    · exact h i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)
  · intro h i hi; exact h i (Finset.mem_univ i)

private noncomputable def gbEmbed {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    {f : FreeWeyl K σ m} (hf : f ≠ 0) : (σ ⊕ σ ⊕ Fin p) → ℕ
  | Sum.inl s => (leader K part k hf).1.1 s
  | Sum.inr (Sum.inl s) => (leader K part k hf).1.2 s
  | Sum.inr (Sum.inr i) => if i ∈ S then
      termBlockOrder part i (leader K part i hf) - termBlockOrder part i (leader K part k hf)
    else 0

/-- **Remark 3.5 (`main.tex:327–329`)**: by Dickson's lemma (`Order.finite_minimalObstructions`
applied per generator component `e : Fin m` on `(σ ⊕ σ ⊕ Fin p) → ℕ`), every submodule `N`
admits a finite `IsMultiGrobnerBasisFrom` for arbitrary `(k, S)`. -/
theorem exists_isMultiGrobnerBasisFrom (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) :
    ∃ G : Finset (FreeWeyl K σ m), IsMultiGrobnerBasisFrom K part k S N G := by
  classical
  let A : Fin m → Set ((σ ⊕ σ ⊕ Fin p) → ℕ) := fun e ↦ {v | ∃ (f : FreeWeyl K σ m)
    (hf : f ≠ 0), f ∈ N ∧ (leader K part k hf).2 = e ∧ gbEmbed part k S hf = v}
  let M : Fin m → Finset ((σ ⊕ σ ⊕ Fin p) → ℕ) := fun e ↦
    (Order.finite_minimalObstructions_avoiding (A e)).toFinset
  have hMsub : ∀ e (v : M e), v.1 ∈ A e := fun e v ↦
    Order.minimalObstructions_avoiding_subset (A e)
      ((Order.finite_minimalObstructions_avoiding (A e)).mem_toFinset.mp v.2)
  choose rep hrep_ne hrep_mem hrep_snd hrep_eq using hMsub
  let G : Finset (FreeWeyl K σ m) :=
    Finset.univ.biUnion fun e : Fin m ↦ (M e).attach.image fun v ↦ rep e v
  refine ⟨G, ?_, ?_, ?_⟩
  · intro g hg; rcases Finset.mem_biUnion.mp hg with ⟨e, _, hge⟩
    rcases Finset.mem_image.mp hge with ⟨v, _, rfl⟩; exact hrep_mem e v
  · intro g hg; rcases Finset.mem_biUnion.mp hg with ⟨e, _, hge⟩
    rcases Finset.mem_image.mp hge with ⟨v, _, rfl⟩; exact hrep_ne e v
  · intro f hf hfN
    let e := (leader K part k hf).2; let vf := gbEmbed part k S hf
    have hvf_not : vf ∉ Order.avoidingMultiIndices (A e) := fun hmem ↦
      Order.mem_avoidingMultiIndices_iff.mp hmem vf ⟨f, hf, hfN, rfl, rfl⟩ le_rfl
    have hnot : ¬ ∀ x ∈ Order.minimalObstructions (Order.avoidingMultiIndices (A e)), ¬ x ≤ vf :=
      mt (Order.isForbiddenBasis_minimalObstructions_avoiding (A e)).mem_iff.mpr hvf_not
    push Not at hnot; rcases hnot with ⟨v, hvmin, hvle⟩
    have hvM : v ∈ M e := (Order.finite_minimalObstructions_avoiding (A e)).mem_toFinset.mpr hvmin
    let g := rep e ⟨v, hvM⟩; have hg : g ≠ 0 := hrep_ne e ⟨v, hvM⟩
    have hle_embed : gbEmbed part k S hg ≤ gbEmbed part k S hf := by
      rw [hrep_eq e ⟨v, hvM⟩]; exact hvle
    have hdiv : termDivides (leader K part k hg) (leader K part k hf) :=
      ⟨hrep_snd e ⟨v, hvM⟩, monDivides_iff.mpr ⟨fun s ↦ hle_embed (Sum.inl s),
        fun s ↦ hle_embed (Sum.inr (Sum.inl s))⟩⟩
    refine ⟨g, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr
      ⟨⟨v, hvM⟩, Finset.mem_attach _ _, rfl⟩⟩, hg, hdiv, fun i hiS ↦ ?_⟩
    have hi_le := hle_embed (Sum.inr (Sum.inr i))
    simp only [gbEmbed, ite_eq_left_iff.mpr fun hnot ↦ absurd hiS hnot] at hi_le
    have hq := termBlockOrder_termQuo part i hdiv
    have hg_le := termBlockOrder_leader_le part i k hg
    have hf_le := termBlockOrder_leader_le part i k hf
    omega

/-- **Remark 3.5 (`main.tex:327–329`)**: every submodule `N` of `FreeWeyl K σ m` admits a finite
generalized Gröbner basis with respect to `(<_0, …, <_{p-1})`. -/
theorem exists_isMultiGrobnerBasis (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) :
    ∃ G : Finset (FreeWeyl K σ m), IsMultiGrobnerBasis K part N G := by
  obtain ⟨G, hG⟩ := exists_isMultiGrobnerBasisFrom K part 0 (Finset.univ.erase 0) N
  exact ⟨G, (isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero K part N G).mpr hG⟩

end MultiReductionAndGrobnerBasis

end Papers.arxiv_2404_02069
