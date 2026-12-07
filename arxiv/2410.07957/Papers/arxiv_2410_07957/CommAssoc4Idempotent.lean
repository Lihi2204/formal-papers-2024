module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.CommAssoc4Class

import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Ring

/-!
# Peirce Decomposition and Complete 4D Complex Commutative Associative Classification

This module establishes the Peirce idempotent decomposition, minimal (local) idempotent existence,
Wedderburn–Malcev splitting of finite-dimensional local unital commutative associative algebras,
low-dimensional local-unital and general normal-form bases, and the unconditional classification
Theorem 3.1 (`exists_commAssoc4Model_equiv` and `existsUnique_commAssoc4Model_equiv`) over
$\mathbb{C}$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».peirceOneSubalg`, `Papers.«arxiv-2410.07957».peirceZeroSubalg`,
  `Papers.«arxiv-2410.07957».exists_local_idempotent`, and
  `Papers.«arxiv-2410.07957».local_unital_decomp`: Peirce decomposition and local unital splitting.
* `Papers.«arxiv-2410.07957».exists_commAssoc4Model_equiv` and
  `Papers.«arxiv-2410.07957».existsUnique_commAssoc4Model_equiv`: complete classification of
  $4$-dimensional complex commutative associative algebras onto $\mathcal{A}_{01}$ through
  $\mathcal{A}_{30}$ up to unique model index.

## Source correspondence

* Section 3, Theorem 3.1 (lines 291–375 of `Poisson_algebras.tex`, citing Burde and de Graaf) ↔
  `exists_commAssoc4Model_equiv` and `existsUnique_commAssoc4Model_equiv`.

## Formalization notes

None in the $4$-dimensional commutative associative algebra classification.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ## Peirce Subalgebras, Minimal Idempotents, and Local Unital Splitting -/

/-- Peirce `$1$`-subalgebra $\{y \in B \mid e \cdot y = y\}$ of an element $e \in B$. -/
def peirceOneSubalg {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (e : B) : NonUnitalSubalgebra ℂ B where
  carrier := {y : B | e * y = y}
  zero_mem' := mul_zero e
  add_mem' {x y} hx hy := by change e * (x + y) = x + y; rw [left_distrib, hx, hy]
  mul_mem' {x y} hx _ := by
    change e * (x * y) = x * y; have hx' : e * x = x := hx; rw [← mul_assoc, hx']
  smul_mem' c {x} hx := by
    change e * (c • x) = c • x; have hx' : e * x = x := hx; rw [mul_smul_comm, hx']

@[simp]
theorem mem_peirceOneSubalg_iff {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] {e y : B} :
    y ∈ peirceOneSubalg e ↔ e * y = y := by rfl

/-- Peirce `$0$`-subalgebra $\{y \in B \mid e \cdot y = 0\}$ of an element $e \in B$. -/
def peirceZeroSubalg {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (e : B) : NonUnitalSubalgebra ℂ B where
  carrier := {y : B | e * y = 0}
  zero_mem' := mul_zero e
  add_mem' {x y} hx hy := by change e * (x + y) = 0; rw [left_distrib, hx, hy, add_zero]
  mul_mem' {x y} hx _ := by
    change e * (x * y) = 0; have hx' : e * x = 0 := hx; rw [← mul_assoc, hx', zero_mul]
  smul_mem' c {x} hx := by
    change e * (c • x) = 0; have hx' : e * x = 0 := hx; rw [mul_smul_comm, hx', smul_zero]

@[simp]
theorem mem_peirceZeroSubalg_iff {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] {e y : B} :
    y ∈ peirceZeroSubalg e ↔ e * y = 0 := by rfl

private lemma finrank_nonUnitalSubalgebra {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    (S : NonUnitalSubalgebra ℂ B) : Module.finrank ℂ S = Module.finrank ℂ S.toSubmodule :=
  S.toSubmoduleEquiv.symm.finrank_eq

private lemma peirceOneSubalg_toSubmodule_eq_range {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] {e : B} (he : e * e = e) :
    (peirceOneSubalg e).toSubmodule = LinearMap.range (lmul e) := by
  ext y; constructor
  · intro hy; refine ⟨y, ?_⟩; rw [lmul_apply]; exact hy
  · rintro ⟨z, rfl⟩; change e * (lmul e z) = lmul e z; rw [lmul_apply, ← mul_assoc, he]

private lemma peirceZeroSubalg_toSubmodule_eq_ker {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (e : B) :
    (peirceZeroSubalg e).toSubmodule = LinearMap.ker (lmul e) := by
  ext y; change e * y = 0 ↔ lmul e y = 0; rw [lmul_apply]

/-- Dimension additivity for Peirce `$1$`- and `$0$`-subalgebras of an idempotent $e$. -/
theorem peirce_finrank_add {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {e : B} (he : e * e = e) :
    Module.finrank ℂ (peirceOneSubalg e) + Module.finrank ℂ (peirceZeroSubalg e) =
      Module.finrank ℂ B := by
  rw [finrank_nonUnitalSubalgebra, finrank_nonUnitalSubalgebra,
    peirceOneSubalg_toSubmodule_eq_range he, peirceZeroSubalg_toSubmodule_eq_ker]
  exact LinearMap.finrank_range_add_finrank_ker (lmul e)

/-- The Peirce `$1$`-subalgebra of a nonzero idempotent has positive dimension. -/
theorem peirceOne_finrank_pos {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {e : B} (he_ne : e ≠ 0) (he : e * e = e) :
    1 ≤ Module.finrank ℂ (peirceOneSubalg e) := by
  have : FiniteDimensional ℂ (peirceOneSubalg e) :=
    Module.Finite.equiv (peirceOneSubalg e).toSubmoduleEquiv
  have : Nontrivial (peirceOneSubalg e) :=
    ⟨⟨⟨e, he⟩, 0, fun h => he_ne (congr_arg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- Elements of the Peirce `$1$`- and `$0$`-subalgebras multiply to zero. -/
theorem peirce_mul_zero {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] {e y z : B}
    (hy : y ∈ peirceOneSubalg e) (hz : z ∈ peirceZeroSubalg e) : y * z = 0 := by
  have hy' : e * y = y := hy; have hz' : e * z = 0 := hz
  rw [← hy', mul_comm e y, mul_assoc, hz', mul_zero]

/-- Decomposition $x = e x + (x - e x)$ of an element along an idempotent $e$. -/
theorem peirce_decomp_elem {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] {e : B} (he : e * e = e) (x : B) :
    e * x ∈ peirceOneSubalg e ∧ x - e * x ∈ peirceZeroSubalg e ∧ x = e * x + (x - e * x) :=
  ⟨by change e * (e * x) = e * x; rw [← mul_assoc, he],
   by change e * (x - e * x) = 0
      rw [sub_eq_add_neg, left_distrib, mul_neg, ← mul_assoc, he, add_neg_cancel],
   (add_sub_cancel (e * x) x).symm⟩

private lemma exists_local_idempotent_aux :
    ∀ n : ℕ, ∀ {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
      [SMulCommClass ℂ B B] [FiniteDimensional ℂ B],
      Module.finrank ℂ B ≤ n → (∃ e₀ : B, e₀ ≠ 0 ∧ e₀ * e₀ = e₀) →
      ∃ e : B, e ≠ 0 ∧ e * e = e ∧ ∀ f : B, e * f = f → f * f = f → f = 0 ∨ f = e
  | 0, B, _, _, _, _, hle, ⟨e₀, he₀_ne, _⟩ => by
      have h0 : Module.finrank ℂ B = 0 := by omega
      have : Subsingleton B := Module.finrank_zero_iff.mp h0
      exact False.elim (he₀_ne (Subsingleton.elim _ _))
  | n + 1, B, _, _, _, _, hle, ⟨e₀, he₀_ne, he₀⟩ => by
      by_cases hloc : ∀ f : B, e₀ * f = f → f * f = f → f = 0 ∨ f = e₀
      · exact ⟨e₀, he₀_ne, he₀, hloc⟩
      · push Not at hloc
        obtain ⟨f, hef, hff, hf_ne, hf_ne_e₀⟩ := hloc
        let S := peirceOneSubalg f
        have : FiniteDimensional ℂ S := Module.Finite.equiv S.toSubmoduleEquiv
        have hdiff_ne : e₀ - f ≠ 0 := sub_ne_zero.mpr hf_ne_e₀.symm
        have hdiff_zero : e₀ - f ∈ peirceZeroSubalg f := by
          change f * (e₀ - f) = 0
          rw [sub_eq_add_neg, left_distrib, mul_neg, mul_comm f e₀, hef, hff, add_neg_cancel]
        have hZ_pos : 1 ≤ Module.finrank ℂ (peirceZeroSubalg f) := by
          have : FiniteDimensional ℂ (peirceZeroSubalg f) :=
            Module.Finite.equiv (peirceZeroSubalg f).toSubmoduleEquiv
          have : Nontrivial (peirceZeroSubalg f) :=
            ⟨⟨⟨e₀ - f, hdiff_zero⟩, 0, fun h => hdiff_ne (congr_arg Subtype.val h)⟩⟩
          exact Module.finrank_pos
        have hadd := peirce_finrank_add hff
        have hS_le : Module.finrank ℂ S ≤ n := by
          change Module.finrank ℂ (peirceOneSubalg f) ≤ n; omega
        obtain ⟨eS, heS_ne, heS_idem, heS_loc⟩ := exists_local_idempotent_aux n hS_le
          ⟨⟨f, hff⟩, fun h => hf_ne (congr_arg Subtype.val h), Subtype.ext hff⟩
        refine ⟨(eS : B), fun h => heS_ne (Subtype.ext h), congr_arg Subtype.val heS_idem, ?_⟩
        intro g heg hgg
        have hgS : g ∈ S := by
          change f * g = g; have heS_f : f * (eS : B) = (eS : B) := eS.2
          rw [← heg, ← mul_assoc, heS_f]
        exact (heS_loc ⟨g, hgS⟩ (Subtype.ext heg) (Subtype.ext hgg)).imp
          (congr_arg Subtype.val) (congr_arg Subtype.val)

/-- Every finite-dimensional complex commutative associative algebra containing a nonzero
idempotent contains a minimal (local) nonzero idempotent $e$. -/
theorem exists_local_idempotent {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    (hex : ∃ e₀ : B, e₀ ≠ 0 ∧ e₀ * e₀ = e₀) :
    ∃ e : B, e ≠ 0 ∧ e * e = e ∧ ∀ f : B, e * f = f → f * f = f → f = 0 ∨ f = e :=
  exists_local_idempotent_aux (Module.finrank ℂ B) le_rfl hex

private lemma powSucc_mul {B : Type*} [NonUnitalCommRing B] (x y : B) :
    ∀ n : ℕ, powSucc (x * y) n = powSucc x n * powSucc y n
  | 0 => by simp
  | n + 1 => by
      rw [powSucc_succ, powSucc_succ, powSucc_succ, powSucc_mul x y n]
      simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma powSucc_of_idem {B : Type*} [Mul B] {g : B} (hg : g * g = g) :
    ∀ n : ℕ, powSucc g n = g
  | 0 => powSucc_zero g
  | n + 1 => by rw [powSucc_succ, powSucc_of_idem hg n, hg]

/-- Nilradical of a complex commutative associative algebra as a non-unital subalgebra. -/
def nilRadicalSubalg (B : Type*) [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] : NonUnitalSubalgebra ℂ B where
  toSubmodule := nilSubspace ℂ B
  mul_mem' {x y} hx _ := by obtain ⟨n, hn⟩ := hx; exact ⟨n, by rw [powSucc_mul, hn, zero_mul]⟩

/-- Wedderburn–Malcev splitting $U = \mathbb{C} e \oplus M$ of a finite-dimensional local unital
complex commutative associative algebra into its identity line and nilradical $M$. -/
theorem local_unital_decomp {U : Type*} [NonUnitalCommRing U] [Module ℂ U]
    [IsScalarTower ℂ U U] [SMulCommClass ℂ U U] [FiniteDimensional ℂ U]
    {e : U} (he_ne : e ≠ 0) (he_unit : ∀ u : U, e * u = u)
    (hloc : ∀ f : U, f * f = f → f = 0 ∨ f = e) :
    let M := nilRadicalSubalg U
    (∀ f : M, f * f = f → f = 0) ∧
    (∀ u : U, ∃ c : ℂ, ∃ m ∈ M, u = c • e + m) ∧
    Module.finrank ℂ M + 1 = Module.finrank ℂ U := by
  intro M
  have he_not_M : e ∉ M := by rintro ⟨n, hn⟩; exact he_ne (powSucc_of_idem (he_unit e) n ▸ hn)
  have hM_free : ∀ f : M, f * f = f → f = 0 := fun f hff => by
    obtain ⟨n, hn⟩ := f.2
    exact Subtype.ext (powSucc_of_idem (congr_arg Subtype.val hff) n ▸ hn)
  have : Nontrivial U := ⟨⟨e, 0, he_ne⟩⟩
  have hspan : ∀ u : U, ∃ c : ℂ, ∃ m ∈ M, u = c • e + m := fun u => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (lmul u)
    obtain ⟨v, hv_mem, hv_ne⟩ := hc.exists_hasEigenvector
    have huv : u * v = c • v := by simpa using Module.End.mem_eigenspace_iff.mp hv_mem
    let m : U := u - c • e
    have hmv : m * v = 0 := by
      change (u - c • e) * v = 0; rw [sub_mul, huv, smul_mul_assoc, he_unit v, sub_self]
    have hm_in : m ∈ M := by
      by_contra hm_not
      obtain ⟨f, hf_ne, hff, w, hfw⟩ :=
        exists_idempotent_of_powSucc_ne_zero (x := m) (fun h => hm_not ⟨_, h⟩)
      rw [(hloc f hff).resolve_left hf_ne] at hfw
      refine hv_ne ?_
      calc v = e * v := (he_unit v).symm
        _ = w * (m * v) := by rw [hfw]; simp only [mul_left_comm, mul_comm]
        _ = 0 := by rw [hmv, mul_zero]
    exact ⟨c, m, hm_in, (add_sub_cancel (c • e) u).symm⟩
  have hdisj : Disjoint (ℂ ∙ e) M.toSubmodule := by
    rw [Submodule.disjoint_def]; intro x hx_e hx_M
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_e
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exfalso; apply he_not_M
      have hmem := M.toSubmodule.smul_mem c⁻¹ hx_M
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
  have hsup : (ℂ ∙ e) ⊔ M.toSubmodule = ⊤ := eq_top_iff.mpr fun u _ => by
    obtain ⟨c, m, hm, rfl⟩ := hspan u
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e)) hm
  have hdim : Module.finrank ℂ M + 1 = Module.finrank ℂ U := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ e) M.toSubmodule
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, finrank_span_singleton he_ne,
      ← finrank_nonUnitalSubalgebra] at hadd
    omega
  exact ⟨hM_free, hspan, hdim⟩

/-! ## Low-Dimensional Local-Unital and General Normal-Form Bases -/

private lemma local_unital_dim1_span {U : Type*} [NonUnitalCommRing U] [Module ℂ U]
    (hdim : Module.finrank ℂ U = 1) {e : U} (he_ne : e ≠ 0) :
    ∀ u : U, ∃ c : ℂ, u = c • e := by
  have : FiniteDimensional ℂ U := Module.finite_of_finrank_pos (by omega)
  have hli : LinearIndependent ℂ ![e] := Fintype.linearIndependent_iff.mpr fun c hc i => by
    fin_cases i; exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hc)).resolve_right he_ne
  let b := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])).ge
  exact fun u => ⟨b.repr u 0, by simpa [Fin.sum_univ_one, b] using (b.sum_repr u).symm⟩

private lemma local_unital_dim2_basis {U : Type*} [NonUnitalCommRing U] [Module ℂ U]
    [IsScalarTower ℂ U U] [SMulCommClass ℂ U U]
    (hdim : Module.finrank ℂ U = 2) {e : U} (he_ne : e ≠ 0) (he_unit : ∀ u : U, e * u = u)
    (hloc : ∀ f : U, f * f = f → f = 0 ∨ f = e) :
    ∃ n₁ : U, (∀ u : U, ∃ c₁ c₂ : ℂ, u = c₁ • e + c₂ • n₁) ∧ e * n₁ = n₁ ∧ n₁ * n₁ = 0 := by
  have : FiniteDimensional ℂ U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hM_free, hspan, hM_dim⟩ := local_unital_decomp he_ne he_unit hloc
  obtain ⟨n₁, _, hM_span, hn₁_sq⟩ := nilpotent_dim1_basis (by omega) hM_free
  refine ⟨(n₁ : U), fun u => ?_, he_unit _, congr_arg Subtype.val hn₁_sq⟩
  obtain ⟨c₁, m, hm, rfl⟩ := hspan u; obtain ⟨c₂, hm_eq⟩ := hM_span ⟨m, hm⟩
  have hm' : m = c₂ • (n₁ : U) := congr_arg Subtype.val hm_eq
  exact ⟨c₁, c₂, by rw [hm']⟩

private lemma local_unital_dim3_basis {U : Type*} [NonUnitalCommRing U] [Module ℂ U]
    [IsScalarTower ℂ U U] [SMulCommClass ℂ U U]
    (hdim : Module.finrank ℂ U = 3) {e : U} (he_ne : e ≠ 0) (he_unit : ∀ u : U, e * u = u)
    (hloc : ∀ f : U, f * f = f → f = 0 ∨ f = e) :
    ∃ n₁ n₂ : U, (∀ u : U, ∃ c₁ c₂ c₃ : ℂ, u = c₁ • e + c₂ • n₁ + c₃ • n₂) ∧
      e * n₁ = n₁ ∧ e * n₂ = n₂ ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = 0 ∧
      (n₁ * n₁ = 0 ∨ n₁ * n₁ = n₂) := by
  have : FiniteDimensional ℂ U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hM_free, hspan, hM_dim⟩ := local_unital_decomp he_ne he_unit hloc
  obtain ⟨n₁, n₂, hM_span, h12, h22, hcases⟩ := nilpotent_dim2_basis (by omega) hM_free
  refine ⟨(n₁ : U), (n₂ : U), fun u => ?_, he_unit _, he_unit _,
    congr_arg Subtype.val h12, congr_arg Subtype.val h22,
    hcases.imp (congr_arg Subtype.val) (congr_arg Subtype.val)⟩
  obtain ⟨c₁, m, hm, rfl⟩ := hspan u; obtain ⟨c₂, c₃, hm_eq⟩ := hM_span ⟨m, hm⟩
  have hm' : m = c₂ • (n₁ : U) + c₃ • (n₂ : U) := congr_arg Subtype.val hm_eq
  exact ⟨c₁, c₂, c₃, by rw [hm', add_assoc]⟩

private lemma local_unital_dim4_basis {U : Type*} [NonUnitalCommRing U] [Module ℂ U]
    [IsScalarTower ℂ U U] [SMulCommClass ℂ U U]
    (hdim : Module.finrank ℂ U = 4) {e : U} (he_ne : e ≠ 0) (he_unit : ∀ u : U, e * u = u)
    (hloc : ∀ f : U, f * f = f → f = 0 ∨ f = e) :
    ∃ n₁ n₂ n₃ : U, (∀ u : U, ∃ c₁ c₂ c₃ c₄ : ℂ, u = c₁ • e + c₂ • n₁ + c₃ • n₂ + c₄ • n₃) ∧
      e * n₁ = n₁ ∧ e * n₂ = n₂ ∧ e * n₃ = n₃ ∧
      n₁ * n₃ = 0 ∧ n₂ * n₃ = 0 ∧ n₃ * n₃ = 0 ∧
      ((n₁ * n₁ = 0 ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = 0) ∨
        (n₁ * n₁ = n₂ ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = 0) ∨
        (n₁ * n₁ = n₃ ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = n₃) ∨
        (n₁ * n₁ = n₂ ∧ n₁ * n₂ = n₃ ∧ n₂ * n₂ = 0)) := by
  have : FiniteDimensional ℂ U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hM_free, hspan, hM_dim⟩ := local_unital_decomp he_ne he_unit hloc
  obtain ⟨n₁, n₂, n₃, hM_span, h13, h23, h33, hcases⟩ := nilpotent_dim3_basis (by omega) hM_free
  refine ⟨(n₁ : U), (n₂ : U), (n₃ : U), fun u => ?_, he_unit _, he_unit _, he_unit _,
    congr_arg Subtype.val h13, congr_arg Subtype.val h23, congr_arg Subtype.val h33, ?_⟩
  · obtain ⟨c₁, m, hm, rfl⟩ := hspan u; obtain ⟨c₂, c₃, c₄, hm_eq⟩ := hM_span ⟨m, hm⟩
    have hm' : m = c₂ • (n₁ : U) + c₃ • (n₂ : U) + c₄ • (n₃ : U) := congr_arg Subtype.val hm_eq
    exact ⟨c₁, c₂, c₃, c₄, by rw [hm']; abel⟩
  · rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨congr_arg Subtype.val a, congr_arg Subtype.val b, congr_arg Subtype.val c⟩
    · exact Or.inr (Or.inl ⟨congr_arg Subtype.val a, congr_arg Subtype.val b,
        congr_arg Subtype.val c⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨congr_arg Subtype.val a, congr_arg Subtype.val b,
        congr_arg Subtype.val c⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨congr_arg Subtype.val a, congr_arg Subtype.val b,
        congr_arg Subtype.val c⟩))

private lemma dim1_basis {R : Type*} [NonUnitalCommRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] (hdim : Module.finrank ℂ R = 1) :
    ∃ r₁ : R, (∀ r : R, ∃ c : ℂ, r = c • r₁) ∧ (r₁ * r₁ = 0 ∨ r₁ * r₁ = r₁) := by
  have : FiniteDimensional ℂ R := Module.finite_of_finrank_pos (by omega)
  by_cases hex : ∃ e : R, e ≠ 0 ∧ e * e = e
  · obtain ⟨e, he_ne, he⟩ := hex
    exact ⟨e, local_unital_dim1_span hdim he_ne, Or.inr he⟩
  · push Not at hex
    have hfree : ∀ e : R, e * e = e → e = 0 := fun e he => by
      by_contra hne; exact hex e hne he
    obtain ⟨n₁, _, hspan, hsq⟩ := nilpotent_dim1_basis hdim hfree
    exact ⟨n₁, hspan, Or.inl hsq⟩

private lemma dim2_basis {R : Type*} [NonUnitalCommRing R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] (hdim : Module.finrank ℂ R = 2) :
    ∃ r₁ r₂ : R, (∀ r : R, ∃ c₁ c₂ : ℂ, r = c₁ • r₁ + c₂ • r₂) ∧
      ((r₁ * r₁ = 0 ∧ r₁ * r₂ = 0 ∧ r₂ * r₂ = 0) ∨
        (r₁ * r₁ = r₂ ∧ r₁ * r₂ = 0 ∧ r₂ * r₂ = 0) ∨
        (r₁ * r₁ = r₁ ∧ r₁ * r₂ = 0 ∧ r₂ * r₂ = 0) ∨
        (r₁ * r₁ = r₁ ∧ r₁ * r₂ = 0 ∧ r₂ * r₂ = r₂) ∨
        (r₁ * r₁ = r₁ ∧ r₁ * r₂ = r₂ ∧ r₂ * r₂ = 0)) := by
  have : FiniteDimensional ℂ R := Module.finite_of_finrank_pos (by omega)
  by_cases hex : ∃ e₀ : R, e₀ ≠ 0 ∧ e₀ * e₀ = e₀
  · obtain ⟨e, he_ne, he, hloc⟩ := exists_local_idempotent hex
    let U := peirceOneSubalg e; let Z := peirceZeroSubalg e
    have : FiniteDimensional ℂ U := Module.Finite.equiv U.toSubmoduleEquiv
    have : FiniteDimensional ℂ Z := Module.Finite.equiv Z.toSubmoduleEquiv
    have hadd : Module.finrank ℂ U + Module.finrank ℂ Z = 2 := (peirce_finrank_add he).trans hdim
    have hUpos : 1 ≤ Module.finrank ℂ U := peirceOne_finrank_pos he_ne he
    have hUle2 : Module.finrank ℂ U ≤ 2 := by omega
    have heU_ne : (⟨e, he⟩ : U) ≠ 0 := fun h => he_ne (congr_arg Subtype.val h)
    have heU_unit : ∀ u : U, (⟨e, he⟩ : U) * u = u := fun u => Subtype.ext u.2
    have heU_loc : ∀ f : U, f * f = f → f = 0 ∨ f = ⟨e, he⟩ := fun f hff =>
      (hloc (f : R) f.2 (congr_arg Subtype.val hff)).imp Subtype.ext Subtype.ext
    rcases eq_or_lt_of_le hUle2 with hU2 | hUlt2
    · obtain ⟨n₁, hUspan, hen₁, hn₁_sq⟩ := local_unital_dim2_basis hU2 heU_ne heU_unit heU_loc
      have hZ0 : Z.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp
        (by rw [← finrank_nonUnitalSubalgebra]; omega)
      refine ⟨e, (n₁ : R), fun r => ?_, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨he, congr_arg Subtype.val hen₁, congr_arg Subtype.val hn₁_sq⟩)))⟩
      obtain ⟨hu, hz, hr⟩ := peirce_decomp_elem he r
      have hz0 : r - e * r = 0 := by
        have hm : r - e * r ∈ Z.toSubmodule := hz; rwa [hZ0, Submodule.mem_bot] at hm
      obtain ⟨c₁, c₂, hu_eq⟩ := hUspan ⟨e * r, hu⟩
      have hu' : e * r = c₁ • e + c₂ • (n₁ : R) := congr_arg Subtype.val hu_eq
      exact ⟨c₁, c₂, by calc r = e * r + (r - e * r) := hr
        _ = c₁ • e + c₂ • (n₁ : R) := by rw [hz0, add_zero, hu']⟩
    · have hU1 : Module.finrank ℂ U = 1 := by omega
      have hUspan := local_unital_dim1_span hU1 heU_ne
      obtain ⟨z₁, hZspan, hz₁_cases⟩ := dim1_basis (R := Z) (by omega)
      have hez : e * (z₁ : R) = 0 := z₁.2
      have hspanR : ∀ r : R, ∃ c₁ c₂ : ℂ, r = c₁ • e + c₂ • (z₁ : R) := fun r => by
        obtain ⟨hu, hz, hr⟩ := peirce_decomp_elem he r
        obtain ⟨c₁, hu_eq⟩ := hUspan ⟨e * r, hu⟩
        obtain ⟨c₂, hz_eq⟩ := hZspan ⟨r - e * r, hz⟩
        have hu' : e * r = c₁ • e := congr_arg Subtype.val hu_eq
        have hz' : r - e * r = c₂ • (z₁ : R) := congr_arg Subtype.val hz_eq
        exact ⟨c₁, c₂, by rw [← hu', ← hz']; exact hr⟩
      rcases hz₁_cases with hz0 | hz_idem
      · exact ⟨e, (z₁ : R), hspanR,
          Or.inr (Or.inr (Or.inl ⟨he, hez, congr_arg Subtype.val hz0⟩))⟩
      · exact ⟨e, (z₁ : R), hspanR,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨he, hez, congr_arg Subtype.val hz_idem⟩)))⟩
  · push Not at hex
    have hfree : ∀ e : R, e * e = e → e = 0 := fun e he => by
      by_contra hne; exact hex e hne he
    obtain ⟨n₁, n₂, hspan, h12, h22, hcases⟩ := nilpotent_dim2_basis hdim hfree
    rcases hcases with h11 | h11
    · exact ⟨n₁, n₂, hspan, Or.inl ⟨h11, h12, h22⟩⟩
    · exact ⟨n₁, n₂, hspan, Or.inr (Or.inl ⟨h11, h12, h22⟩)⟩

private lemma dim3_basis {R : Type*} [NonUnitalCommRing R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] (hdim : Module.finrank ℂ R = 3) :
    ∃ r₁ r₂ r₃ : R, (∀ r : R, ∃ c₁ c₂ c₃ : ℂ, r = c₁ • r₁ + c₂ • r₂ + c₃ • r₃) ∧
      ((r₁ * r₁ = 0 ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₂ ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₃ ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = r₃ ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₂ ∧ r₁ * r₂ = r₃ ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = r₂ ∧ r₁ * r₃ = r₃ ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = r₂ ∧ r₁ * r₃ = r₃ ∧ r₂ * r₂ = r₃ ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = r₂ ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = r₂ ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = r₃) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = 0 ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = r₃ ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = r₂ ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = 0) ∨
       (r₁ * r₁ = r₁ ∧ r₁ * r₂ = 0 ∧ r₁ * r₃ = 0 ∧ r₂ * r₂ = r₂ ∧ r₂ * r₃ = 0 ∧ r₃ * r₃ = r₃)) := by
  have : FiniteDimensional ℂ R := Module.finite_of_finrank_pos (by omega)
  by_cases hex : ∃ e₀ : R, e₀ ≠ 0 ∧ e₀ * e₀ = e₀
  · obtain ⟨e, he_ne, he, hloc⟩ := exists_local_idempotent hex
    let U := peirceOneSubalg e; let Z := peirceZeroSubalg e
    have : FiniteDimensional ℂ U := Module.Finite.equiv U.toSubmoduleEquiv
    have : FiniteDimensional ℂ Z := Module.Finite.equiv Z.toSubmoduleEquiv
    have hadd : Module.finrank ℂ U + Module.finrank ℂ Z = 3 := (peirce_finrank_add he).trans hdim
    have hUpos : 1 ≤ Module.finrank ℂ U := peirceOne_finrank_pos he_ne he
    have hUle3 : Module.finrank ℂ U ≤ 3 := by omega
    have heU_ne : (⟨e, he⟩ : U) ≠ 0 := fun h => he_ne (congr_arg Subtype.val h)
    have heU_unit : ∀ u : U, (⟨e, he⟩ : U) * u = u := fun u => Subtype.ext u.2
    have heU_loc : ∀ f : U, f * f = f → f = 0 ∨ f = ⟨e, he⟩ := fun f hff =>
      (hloc (f : R) f.2 (congr_arg Subtype.val hff)).imp Subtype.ext Subtype.ext
    rcases eq_or_lt_of_le hUle3 with hU3 | hUlt3
    · obtain ⟨n₁, n₂, hUspan, he1, he2, h12, h22, hcases⟩ :=
        local_unital_dim3_basis hU3 heU_ne heU_unit heU_loc
      have hZ0 : Z.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp
        (by rw [← finrank_nonUnitalSubalgebra]; omega)
      have hspanR : ∀ r : R, ∃ c₁ c₂ c₃ : ℂ, r = c₁ • e + c₂ • (n₁ : R) + c₃ • (n₂ : R) :=
        fun r => by
          obtain ⟨hu, hz, hr⟩ := peirce_decomp_elem he r
          have hz0 : r - e * r = 0 := by
            have hm : r - e * r ∈ Z.toSubmodule := hz; rwa [hZ0, Submodule.mem_bot] at hm
          obtain ⟨c₁, c₂, c₃, hu_eq⟩ := hUspan ⟨e * r, hu⟩
          have hu' : e * r = c₁ • e + c₂ • (n₁ : R) + c₃ • (n₂ : R) :=
            congr_arg Subtype.val hu_eq
          exact ⟨c₁, c₂, c₃, by calc r = e * r + (r - e * r) := hr
            _ = c₁ • e + c₂ • (n₁ : R) + c₃ • (n₂ : R) := by rw [hz0, add_zero, hu']⟩
      rcases hcases with h11 | h11
      · exact ⟨e, (n₁ : R), (n₂ : R), hspanR, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨he, congr_arg Subtype.val he1, congr_arg Subtype.val he2, congr_arg Subtype.val h11,
            congr_arg Subtype.val h12, congr_arg Subtype.val h22⟩⟩
      · exact ⟨e, (n₁ : R), (n₂ : R), hspanR, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨he, congr_arg Subtype.val he1, congr_arg Subtype.val he2,
            congr_arg Subtype.val h11, congr_arg Subtype.val h12, congr_arg Subtype.val h22⟩⟩
    · have hUle2 : Module.finrank ℂ U ≤ 2 := by omega
      rcases eq_or_lt_of_le hUle2 with hU2 | hUlt2
      · obtain ⟨n₁, hUspan, he1, hn₁_sq⟩ := local_unital_dim2_basis hU2 heU_ne heU_unit heU_loc
        obtain ⟨z₁, hZspan, hz_cases⟩ := dim1_basis (R := Z) (by omega)
        have hspanR : ∀ r : R, ∃ c₁ c₂ c₃ : ℂ, r = c₁ • e + c₂ • (n₁ : R) + c₃ • (z₁ : R) :=
          fun r => by
            obtain ⟨hu, hz, hr⟩ := peirce_decomp_elem he r
            obtain ⟨c₁, c₂, hu_eq⟩ := hUspan ⟨e * r, hu⟩
            obtain ⟨c₃, hz_eq⟩ := hZspan ⟨r - e * r, hz⟩
            have hu' : e * r = c₁ • e + c₂ • (n₁ : R) := congr_arg Subtype.val hu_eq
            have hz' : r - e * r = c₃ • (z₁ : R) := congr_arg Subtype.val hz_eq
            exact ⟨c₁, c₂, c₃, by rw [← hu', ← hz']; exact hr⟩
        have hez : e * (z₁ : R) = 0 := z₁.2
        have hnz : (n₁ : R) * (z₁ : R) = 0 := peirce_mul_zero n₁.2 z₁.2
        rcases hz_cases with hz0 | hz_idem
        · exact ⟨e, (n₁ : R), (z₁ : R), hspanR,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨he, congr_arg Subtype.val he1, hez, congr_arg Subtype.val hn₁_sq, hnz,
                congr_arg Subtype.val hz0⟩⟩
        · exact ⟨e, (n₁ : R), (z₁ : R), hspanR,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨he, congr_arg Subtype.val he1, hez, congr_arg Subtype.val hn₁_sq, hnz,
                congr_arg Subtype.val hz_idem⟩⟩
      · have hU1 : Module.finrank ℂ U = 1 := by omega
        have hUspan := local_unital_dim1_span hU1 heU_ne
        obtain ⟨z₁, z₂, hZspan, hz_cases⟩ := dim2_basis (R := Z) (by omega)
        have hspanR : ∀ r : R, ∃ c₁ c₂ c₃ : ℂ, r = c₁ • e + c₂ • (z₁ : R) + c₃ • (z₂ : R) :=
          fun r => by
            obtain ⟨hu, hz, hr⟩ := peirce_decomp_elem he r
            obtain ⟨c₁, hu_eq⟩ := hUspan ⟨e * r, hu⟩
            obtain ⟨c₂, c₃, hz_eq⟩ := hZspan ⟨r - e * r, hz⟩
            have hu' : e * r = c₁ • e := congr_arg Subtype.val hu_eq
            have hz' : r - e * r = c₂ • (z₁ : R) + c₃ • (z₂ : R) := congr_arg Subtype.val hz_eq
            exact ⟨c₁, c₂, c₃, by rw [add_assoc, ← hu', ← hz']; exact hr⟩
        have he1 : e * (z₁ : R) = 0 := z₁.2
        have he2 : e * (z₂ : R) = 0 := z₂.2
        rcases hz_cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact ⟨e, (z₁ : R), (z₂ : R), hspanR,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨he, he1, he2, congr_arg Subtype.val a, congr_arg Subtype.val b,
                congr_arg Subtype.val c⟩⟩
        · exact ⟨e, (z₁ : R), (z₂ : R), hspanR,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inl ⟨he, he1, he2, congr_arg Subtype.val a, congr_arg Subtype.val b,
                congr_arg Subtype.val c⟩⟩
        · exact ⟨e, (z₁ : R), (z₂ : R), hspanR,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inl ⟨he, he1, he2, congr_arg Subtype.val a,
                congr_arg Subtype.val b, congr_arg Subtype.val c⟩⟩
        · exact ⟨e, (z₁ : R), (z₂ : R), hspanR,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr ⟨he, he1, he2, congr_arg Subtype.val a,
                congr_arg Subtype.val b, congr_arg Subtype.val c⟩⟩
        · refine ⟨(z₁ : R), (z₂ : R), e, fun r => ?_,
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨congr_arg Subtype.val a, congr_arg Subtype.val b, by rw [mul_comm]; exact he1,
                congr_arg Subtype.val c, by rw [mul_comm]; exact he2, he⟩⟩
          obtain ⟨c₁, c₂, c₃, rfl⟩ := hspanR r; exact ⟨c₂, c₃, c₁, by abel⟩
  · push Not at hex
    have hfree : ∀ e : R, e * e = e → e = 0 := fun e he => by
      by_contra hne; exact hex e hne he
    obtain ⟨n₁, n₂, n₃, hspan, h13, h23, h33, hcases⟩ := nilpotent_dim3_basis hdim hfree
    rcases hcases with ⟨h11, h12, h22⟩ | ⟨h11, h12, h22⟩ | ⟨h11, h12, h22⟩ | ⟨h11, h12, h22⟩
    · exact ⟨n₁, n₂, n₃, hspan, Or.inl ⟨h11, h12, h13, h22, h23, h33⟩⟩
    · exact ⟨n₁, n₂, n₃, hspan, Or.inr (Or.inl ⟨h11, h12, h13, h22, h23, h33⟩)⟩
    · exact ⟨n₁, n₂, n₃, hspan, Or.inr (Or.inr (Or.inl ⟨h11, h12, h13, h22, h23, h33⟩))⟩
    · exact ⟨n₁, n₂, n₃, hspan, Or.inr (Or.inr (Or.inr (Or.inl ⟨h11, h12, h13, h22, h23, h33⟩)))⟩

/-! ## Four-Dimensional Non-Nilpotent Classification ($\mathcal{A}_{10}$–$\mathcal{A}_{30}$) -/

private lemma exists_commAssoc4Model_equiv_of_idempotent {A : Type*} [NonUnitalCommRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hdim : Module.finrank ℂ A = 4) (hex : ∃ e₀ : A, e₀ ≠ 0 ∧ e₀ * e₀ = e₀) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  have : FiniteDimensional ℂ A := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e, he_ne, he, hloc⟩ := exists_local_idempotent hex
  let U := peirceOneSubalg e; let Z := peirceZeroSubalg e
  have : FiniteDimensional ℂ U := Module.Finite.equiv U.toSubmoduleEquiv
  have : FiniteDimensional ℂ Z := Module.Finite.equiv Z.toSubmoduleEquiv
  have hadd : Module.finrank ℂ U + Module.finrank ℂ Z = 4 := (peirce_finrank_add he).trans hdim
  have hUpos : 1 ≤ Module.finrank ℂ U := peirceOne_finrank_pos he_ne he
  have hUle4 : Module.finrank ℂ U ≤ 4 := by omega
  have heU_ne : (⟨e, he⟩ : U) ≠ 0 := fun h => he_ne (congr_arg Subtype.val h)
  have heU_unit : ∀ u : U, (⟨e, he⟩ : U) * u = u := fun u => Subtype.ext u.2
  have heU_loc : ∀ f : U, f * f = f → f = 0 ∨ f = ⟨e, he⟩ := fun f hff =>
    (hloc (f : A) f.2 (congr_arg Subtype.val hff)).imp Subtype.ext Subtype.ext
  rcases eq_or_lt_of_le hUle4 with hU4 | hUlt4
  · -- dim U = 4: A15, A16, A18, A17
    obtain ⟨n₁, n₂, n₃, hUspan, he1, he2, he3, h13, h23, h33, hcases⟩ :=
      local_unital_dim4_basis hU4 heU_ne heU_unit heU_loc
    have hZ0 : Z.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp
      (by rw [← finrank_nonUnitalSubalgebra]; omega)
    have hspanA : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ, a = c₁ • e + c₂ • (n₁ : A) + c₃ • (n₂ : A) +
        c₄ • (n₃ : A) := fun a => by
      obtain ⟨hu, hz, ha⟩ := peirce_decomp_elem he a
      have hz0 : a - e * a = 0 := by
        have hm : a - e * a ∈ Z.toSubmodule := hz; rwa [hZ0, Submodule.mem_bot] at hm
      obtain ⟨c₁, c₂, c₃, c₄, hu_eq⟩ := hUspan ⟨e * a, hu⟩
      have hu' : e * a = c₁ • e + c₂ • (n₁ : A) + c₃ • (n₂ : A) + c₄ • (n₃ : A) :=
        congr_arg Subtype.val hu_eq
      exact ⟨c₁, c₂, c₃, c₄, by calc a = e * a + (a - e * a) := ha
        _ = c₁ • e + c₂ • (n₁ : A) + c₃ • (n₂ : A) + c₄ • (n₃ : A) := by rw [hz0, add_zero, hu']⟩
    have he1' : e * (n₁ : A) = n₁ := congr_arg Subtype.val he1
    have he2' : e * (n₂ : A) = n₂ := congr_arg Subtype.val he2
    have he3' : e * (n₃ : A) = n₃ := congr_arg Subtype.val he3
    have h13' : (n₁ : A) * n₃ = 0 := congr_arg Subtype.val h13
    have h23' : (n₂ : A) * n₃ = 0 := congr_arg Subtype.val h23
    have h33' : (n₃ : A) * n₃ = 0 := congr_arg Subtype.val h33
    rcases hcases with ⟨h11, h12, h22⟩ | ⟨h11, h12, h22⟩ | ⟨h11, h12, h22⟩ | ⟨h11, h12, h22⟩
    · have h11' : (n₁ : A) * n₁ = 0 := congr_arg Subtype.val h11
      have h12' : (n₁ : A) * n₂ = 0 := congr_arg Subtype.val h12
      have h22' : (n₂ : A) * n₂ = 0 := congr_arg Subtype.val h22
      refine exists_model_of_span4 .a15 hdim e n₁ n₂ n₃ hspanA ?_
      rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [he, he1', he2', he3', h11', h12', h13', h22', h23', h33']
    · have h11' : (n₁ : A) * n₁ = n₂ := congr_arg Subtype.val h11
      have h12' : (n₁ : A) * n₂ = 0 := congr_arg Subtype.val h12
      have h22' : (n₂ : A) * n₂ = 0 := congr_arg Subtype.val h22
      refine exists_model_of_span4 .a16 hdim e n₁ n₂ n₃ hspanA ?_
      rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [he, he1', he2', he3', h11', h12', h13', h22', h23', h33']
    · have h11' : (n₁ : A) * n₁ = n₃ := congr_arg Subtype.val h11
      have h12' : (n₁ : A) * n₂ = 0 := congr_arg Subtype.val h12
      have h22' : (n₂ : A) * n₂ = n₃ := congr_arg Subtype.val h22
      refine exists_model_of_span4 .a18 hdim e n₁ n₂ n₃ hspanA ?_
      rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [he, he1', he2', he3', h11', h12', h13', h22', h23', h33']
    · have h11' : (n₁ : A) * n₁ = n₂ := congr_arg Subtype.val h11
      have h12' : (n₁ : A) * n₂ = n₃ := congr_arg Subtype.val h12
      have h22' : (n₂ : A) * n₂ = 0 := congr_arg Subtype.val h22
      refine exists_model_of_span4 .a17 hdim e n₁ n₂ n₃ hspanA ?_
      rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [he, he1', he2', he3', h11', h12', h13', h22', h23', h33']
  · have hUle3 : Module.finrank ℂ U ≤ 3 := by omega
    rcases eq_or_lt_of_le hUle3 with hU3 | hUlt3
    · -- dim U = 3, dim Z = 1: A21, A22, A13, A14
      obtain ⟨n₁, n₂, hUspan, he1, he2, h12, h22, hUcases⟩ :=
        local_unital_dim3_basis hU3 heU_ne heU_unit heU_loc
      obtain ⟨z₁, hZspan, hZcases⟩ := dim1_basis (R := Z) (by omega)
      have hspanA : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ,
          a = c₁ • e + c₂ • (n₁ : A) + c₃ • (n₂ : A) + c₄ • (z₁ : A) := fun a => by
        obtain ⟨hu, hz, ha⟩ := peirce_decomp_elem he a
        obtain ⟨c₁, c₂, c₃, hu_eq⟩ := hUspan ⟨e * a, hu⟩
        obtain ⟨c₄, hz_eq⟩ := hZspan ⟨a - e * a, hz⟩
        have hu' : e * a = c₁ • e + c₂ • (n₁ : A) + c₃ • (n₂ : A) := congr_arg Subtype.val hu_eq
        have hz' : a - e * a = c₄ • (z₁ : A) := congr_arg Subtype.val hz_eq
        exact ⟨c₁, c₂, c₃, c₄, by rw [← hu', ← hz']; exact ha⟩
      have he1' : e * (n₁ : A) = n₁ := congr_arg Subtype.val he1
      have he2' : e * (n₂ : A) = n₂ := congr_arg Subtype.val he2
      have h12' : (n₁ : A) * n₂ = 0 := congr_arg Subtype.val h12
      have h22' : (n₂ : A) * n₂ = 0 := congr_arg Subtype.val h22
      have hez : e * (z₁ : A) = 0 := z₁.2
      have h1z : (n₁ : A) * z₁ = 0 := peirce_mul_zero n₁.2 z₁.2
      have h2z : (n₂ : A) * z₁ = 0 := peirce_mul_zero n₂.2 z₁.2
      rcases hZcases with hz0 | hz_idem
      · have hzz : (z₁ : A) * z₁ = 0 := congr_arg Subtype.val hz0
        rcases hUcases with h11 | h11
        · have h11' : (n₁ : A) * n₁ = 0 := congr_arg Subtype.val h11
          refine exists_model_of_span4 .a21 hdim e n₁ n₂ z₁ hspanA ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1', he2', hez, h11', h12', h1z, h22', h2z, hzz]
        · have h11' : (n₁ : A) * n₁ = n₂ := congr_arg Subtype.val h11
          refine exists_model_of_span4 .a22 hdim e n₁ n₂ z₁ hspanA ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1', he2', hez, h11', h12', h1z, h22', h2z, hzz]
      · have hzz : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val hz_idem
        have hze : (z₁ : A) * e = 0 := by rw [mul_comm, hez]
        have hz1 : (z₁ : A) * n₁ = 0 := by rw [mul_comm, h1z]
        have hz2 : (z₁ : A) * n₂ = 0 := by rw [mul_comm, h2z]
        have hspanA' : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ,
            a = c₁ • (z₁ : A) + c₂ • e + c₃ • (n₁ : A) + c₄ • (n₂ : A) := fun a => by
          obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspanA a; exact ⟨c₄, c₁, c₂, c₃, by abel⟩
        rcases hUcases with h11 | h11
        · have h11' : (n₁ : A) * n₁ = 0 := congr_arg Subtype.val h11
          refine exists_model_of_span4 .a13 hdim z₁ e n₁ n₂ hspanA' ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hzz, hze, hz1, hz2, he, he1', he2', h11', h12', h22']
        · have h11' : (n₁ : A) * n₁ = n₂ := congr_arg Subtype.val h11
          refine exists_model_of_span4 .a14 hdim z₁ e n₁ n₂ hspanA' ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hzz, hze, hz1, hz2, he, he1', he2', h11', h12', h22']
    · have hUle2 : Module.finrank ℂ U ≤ 2 := by omega
      rcases eq_or_lt_of_le hUle2 with hU2 | hUlt2
      · -- dim U = 2, dim Z = 2: A25, A26, A20, A11, A12
        obtain ⟨n₁, hUspan, he1, hn₁_sq⟩ := local_unital_dim2_basis hU2 heU_ne heU_unit heU_loc
        obtain ⟨z₁, z₂, hZspan, hZcases⟩ := dim2_basis (R := Z) (by omega)
        have hspanA : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ,
            a = c₁ • e + c₂ • (n₁ : A) + c₃ • (z₁ : A) + c₄ • (z₂ : A) := fun a => by
          obtain ⟨hu, hz, ha⟩ := peirce_decomp_elem he a
          obtain ⟨c₁, c₂, hu_eq⟩ := hUspan ⟨e * a, hu⟩
          obtain ⟨c₃, c₄, hz_eq⟩ := hZspan ⟨a - e * a, hz⟩
          have hu' : e * a = c₁ • e + c₂ • (n₁ : A) := congr_arg Subtype.val hu_eq
          have hz' : a - e * a = c₃ • (z₁ : A) + c₄ • (z₂ : A) := congr_arg Subtype.val hz_eq
          exact ⟨c₁, c₂, c₃, c₄, by rw [add_assoc, ← hu', ← hz']; exact ha⟩
        have he1' : e * (n₁ : A) = n₁ := congr_arg Subtype.val he1
        have hn11 : (n₁ : A) * n₁ = 0 := congr_arg Subtype.val hn₁_sq
        have hez1 : e * (z₁ : A) = 0 := z₁.2; have hez2 : e * (z₂ : A) = 0 := z₂.2
        have hnz1 : (n₁ : A) * z₁ = 0 := peirce_mul_zero n₁.2 z₁.2
        have hnz2 : (n₁ : A) * z₂ = 0 := peirce_mul_zero n₁.2 z₂.2
        rcases hZcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · have hz11 : (z₁ : A) * z₁ = 0 := congr_arg Subtype.val a
          have hz12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have hz22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val c
          refine exists_model_of_span4 .a25 hdim e n₁ z₁ z₂ hspanA ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1', hez1, hez2, hn11, hnz1, hnz2, hz11, hz12, hz22]
        · have hz11 : (z₁ : A) * z₁ = z₂ := congr_arg Subtype.val a
          have hz12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have hz22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val c
          refine exists_model_of_span4 .a26 hdim e n₁ z₁ z₂ hspanA ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1', hez1, hez2, hn11, hnz1, hnz2, hz11, hz12, hz22]
        · have hz11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have hz12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have hz22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val c
          have hz1e : (z₁ : A) * e = 0 := by rw [mul_comm, hez1]
          have hz1n : (z₁ : A) * n₁ = 0 := by rw [mul_comm, hnz1]
          refine exists_model_of_span4 .a20 hdim z₁ e n₁ z₂ (fun a => ?_) ?_
          · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspanA a; exact ⟨c₃, c₁, c₂, c₄, by abel⟩
          · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [hz11, hz1e, hz1n, hz12, he, he1', hez2, hn11, hnz2, hz22]
        · have hz11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have hz12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have hz22 : (z₂ : A) * z₂ = z₂ := congr_arg Subtype.val c
          have hz1e : (z₁ : A) * e = 0 := by rw [mul_comm, hez1]
          have hz1n : (z₁ : A) * n₁ = 0 := by rw [mul_comm, hnz1]
          have hz2e : (z₂ : A) * e = 0 := by rw [mul_comm, hez2]
          have hz2n : (z₂ : A) * n₁ = 0 := by rw [mul_comm, hnz2]
          refine exists_model_of_span4 .a11 hdim z₁ z₂ e n₁ (fun a => ?_) ?_
          · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspanA a; exact ⟨c₃, c₄, c₁, c₂, by abel⟩
          · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [hz11, hz12, hz1e, hz1n, hz22, hz2e, hz2n, he, he1', hn11]
        · have hz11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have hz12 : (z₁ : A) * z₂ = z₂ := congr_arg Subtype.val b
          have hz22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val c
          refine exists_model_of_span4 .a12 hdim e n₁ z₁ z₂ hspanA ?_
          rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1', hez1, hez2, hn11, hnz1, hnz2, hz11, hz12, hz22]
      · -- dim U = 1, dim Z = 3
        have hU1 : Module.finrank ℂ U = 1 := by omega
        have hUspan := local_unital_dim1_span hU1 heU_ne
        obtain ⟨z₁, z₂, z₃, hZspan, hZcases⟩ := dim3_basis (R := Z) (by omega)
        have hspanA : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ,
            a = c₁ • e + c₂ • (z₁ : A) + c₃ • (z₂ : A) + c₄ • (z₃ : A) := fun a => by
          obtain ⟨hu, hz, ha⟩ := peirce_decomp_elem he a
          obtain ⟨c₁, hu_eq⟩ := hUspan ⟨e * a, hu⟩
          obtain ⟨c₂, c₃, c₄, hz_eq⟩ := hZspan ⟨a - e * a, hz⟩
          have hu' : e * a = c₁ • e := congr_arg Subtype.val hu_eq
          have hz' : a - e * a = c₂ • (z₁ : A) + c₃ • (z₂ : A) + c₄ • (z₃ : A) :=
            congr_arg Subtype.val hz_eq
          exact ⟨c₁, c₂, c₃, c₄, by
            calc a = e * a + (a - e * a) := ha
              _ = c₁ • e + (c₂ • (z₁ : A) + c₃ • (z₂ : A) + c₄ • (z₃ : A)) := by
                rw [← hu', ← hz']
              _ = c₁ • e + c₂ • (z₁ : A) + c₃ • (z₂ : A) + c₄ • (z₃ : A) := by abel⟩
        have he1 : e * (z₁ : A) = 0 := z₁.2; have he2 : e * (z₂ : A) = 0 := z₂.2
        have he3 : e * (z₃ : A) = 0 := z₃.2
        have h_std : ∀ (t : CommAssoc4Tag),
            MatchesTable4 t e (z₁ : A) (z₂ : A) (z₃ : A) →
            ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) :=
          fun t hm => exists_model_of_span4 t hdim e z₁ z₂ z₃ hspanA hm
        rcases hZcases with
          ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ |
          ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ |
          ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩
        · apply h_std .a27; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = 0 := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a29; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₂ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · -- Z: z₁²=z₃, z₂²=z₃ → A28 via (e, z₁ - I z₂, (1/2)(z₁ + I z₂), z₃)
          have h11 : (z₁ : A) * z₁ = z₃ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = z₃ := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          have h21 : (z₂ : A) * z₁ = 0 := by rw [mul_comm, h12]
          let w₁ : A := (z₁ : A) + (-Complex.I) • (z₂ : A)
          let w₂ : A := (2⁻¹ : ℂ) • (z₁ : A) + (Complex.I * 2⁻¹) • (z₂ : A)
          have hew1 : e * w₁ = 0 := by simp [w₁, left_distrib, mul_smul_comm, he1, he2]
          have hew2 : e * w₂ = 0 := by simp [w₂, left_distrib, mul_smul_comm, he1, he2]
          have hw13 : w₁ * (z₃ : A) = 0 := by simp [w₁, right_distrib, smul_mul_assoc, h13, h23]
          have hw23 : w₂ * (z₃ : A) = 0 := by simp [w₂, right_distrib, smul_mul_assoc, h13, h23]
          have hw11 : w₁ * w₁ = 0 := by
            simp only [w₁, left_distrib, right_distrib, smul_mul_assoc, mul_smul_comm, smul_smul,
              h11, h12, h21, h22, smul_zero, add_zero, zero_add]
            have hI : (-Complex.I) * (-Complex.I) = -1 := by
              calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
                _ = -1 := Complex.I_sq
            rw [hI, neg_one_smul, add_neg_cancel]
          have hw22 : w₂ * w₂ = 0 := by
            simp only [w₂, left_distrib, right_distrib, smul_mul_assoc, mul_smul_comm, smul_smul,
              h11, h12, h21, h22, smul_zero, add_zero, zero_add, ← add_smul]
            have hI : (2⁻¹ : ℂ) * 2⁻¹ + Complex.I * 2⁻¹ * (Complex.I * 2⁻¹) = 0 := by
              calc (2⁻¹ : ℂ) * 2⁻¹ + Complex.I * 2⁻¹ * (Complex.I * 2⁻¹)
                  = (1 + Complex.I ^ 2) * (2⁻¹ * 2⁻¹) := by ring
                _ = 0 := by rw [Complex.I_sq]; ring
            rw [hI, zero_smul]
          have hw12 : w₁ * w₂ = (z₃ : A) := by
            simp only [w₁, w₂, left_distrib, right_distrib, smul_mul_assoc, mul_smul_comm,
              smul_smul, h11, h12, h21, h22, smul_zero, add_zero, zero_add, ← add_smul]
            have hI : (2⁻¹ : ℂ) + Complex.I * 2⁻¹ * (-Complex.I) = 1 := by
              calc (2⁻¹ : ℂ) + Complex.I * 2⁻¹ * (-Complex.I)
                  = (1 - Complex.I ^ 2) * 2⁻¹ := by ring
                _ = 1 := by rw [Complex.I_sq]; norm_num
            rw [hI, one_smul]
          refine exists_model_of_span4 .a28 hdim e w₁ w₂ z₃ (fun a => ?_) ?_
          · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspanA a
            refine ⟨c₁, (2⁻¹ : ℂ) * c₂ + (Complex.I * 2⁻¹) * c₃, c₂ - Complex.I * c₃, c₄, ?_⟩
            have hinv1 : ((2⁻¹ : ℂ) * c₂ + Complex.I * 2⁻¹ * c₃) + (c₂ - Complex.I * c₃) * 2⁻¹ =
                c₂ := by norm_num; ring
            have hinv2 : ((2⁻¹ : ℂ) * c₂ + Complex.I * 2⁻¹ * c₃) * (-Complex.I) +
                (c₂ - Complex.I * c₃) * (Complex.I * 2⁻¹) = c₃ := by
              calc ((2⁻¹ : ℂ) * c₂ + Complex.I * 2⁻¹ * c₃) * (-Complex.I) +
                  (c₂ - Complex.I * c₃) * (Complex.I * 2⁻¹)
                  = -Complex.I ^ 2 * c₃ := by ring
                _ = c₃ := by rw [Complex.I_sq]; ring
            symm
            calc c₁ • e + ((2⁻¹ : ℂ) * c₂ + Complex.I * 2⁻¹ * c₃) • w₁ +
                  (c₂ - Complex.I * c₃) • w₂ + c₄ • (z₃ : A)
                = c₁ • e +
                    (((2⁻¹ : ℂ) * c₂ + Complex.I * 2⁻¹ * c₃) + (c₂ - Complex.I * c₃) * 2⁻¹) •
                      (z₁ : A) +
                    (((2⁻¹ : ℂ) * c₂ + Complex.I * 2⁻¹ * c₃) * (-Complex.I) +
                      (c₂ - Complex.I * c₃) * (Complex.I * 2⁻¹)) • (z₂ : A) +
                    c₄ • (z₃ : A) := by
                  simp only [w₁, w₂, smul_add, add_smul, smul_smul]; abel
              _ = c₁ • e + c₂ • (z₁ : A) + c₃ • (z₂ : A) + c₄ • (z₃ : A) := by rw [hinv1, hinv2]
          · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [he, hew1, hew2, he3, hw11, hw12, hw13, hw22, hw23, h33]
        · apply h_std .a30; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₂ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = z₃ := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a13; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = z₂ := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = z₃ := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a14; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = z₂ := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = z₃ := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = z₃ := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a20; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = z₂ := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = z₂ := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = z₃ := congr_arg Subtype.val g
          have h31 : (z₃ : A) * z₁ = 0 := by rw [mul_comm, h13]
          have h32 : (z₃ : A) * z₂ = 0 := by rw [mul_comm, h23]
          refine exists_model_of_span4 .a11 hdim e z₃ z₁ z₂ (fun a => ?_) ?_
          · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspanA a; exact ⟨c₁, c₄, c₂, c₃, by abel⟩
          · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [he, he3, he1, he2, h33, h31, h32, h11, h12, h22]
        · apply h_std .a23; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = 0 := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a24; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = z₃ := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a19; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = z₂ := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = 0 := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]
        · apply h_std .a10; rw [matchesTable4_iff]
          have h11 : (z₁ : A) * z₁ = z₁ := congr_arg Subtype.val a
          have h12 : (z₁ : A) * z₂ = 0 := congr_arg Subtype.val b
          have h13 : (z₁ : A) * z₃ = 0 := congr_arg Subtype.val c
          have h22 : (z₂ : A) * z₂ = z₂ := congr_arg Subtype.val d
          have h23 : (z₂ : A) * z₃ = 0 := congr_arg Subtype.val f
          have h33 : (z₃ : A) * z₃ = z₃ := congr_arg Subtype.val g
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [he, he1, he2, he3, h11, h12, h13, h22, h23, h33]

/-! ## Complete Four-Dimensional Classification (Theorem 3.1) -/

/-- **Theorem 3.1** (existence): Every $4$-dimensional complex commutative associative algebra is
isomorphic as a non-unital $\mathbb{C}$-algebra to one of the 30 canonical models
$\mathcal{A}_{01}$ through $\mathcal{A}_{30}$. -/
theorem exists_commAssoc4Model_equiv (A : Type*) [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hdim : Module.finrank ℂ A = 4) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  by_cases hex : ∃ e₀ : A, e₀ ≠ 0 ∧ e₀ * e₀ = e₀
  · exact exists_commAssoc4Model_equiv_of_idempotent hdim hex
  · push Not at hex
    exact exists_commAssoc4Model_equiv_of_idempotent_free hdim fun e he => by
      by_contra hne; exact hex e hne he

/-- **Theorem 3.1** (existence and uniqueness): Every $4$-dimensional complex commutative
associative algebra is isomorphic to a unique canonical model among $\mathcal{A}_{01}$ through
$\mathcal{A}_{30}$. -/
theorem existsUnique_commAssoc4Model_equiv (A : Type*) [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hdim : Module.finrank ℂ A = 4) :
    ∃! k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  obtain ⟨k, ⟨ek⟩⟩ := exists_commAssoc4Model_equiv A hdim
  refine ⟨k, ⟨ek⟩, fun j ⟨ej⟩ => ?_⟩
  exact (commAssoc4Model_nonempty_equiv_iff j k).mp ⟨ej.symm.trans ek⟩

end Papers.arxiv_2410_07957

end
