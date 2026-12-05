module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Han Mao Kiah, Son Hoang
   Dau, Eitan Yaakobi, "Private Repair of a Single Erasure in Reed-Solomon Codes",
   arXiv:2405.06583 (v1), https://arxiv.org/abs/2405.06583. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2405_06583.Defs

import Mathlib.LinearAlgebra.Trace

/-!
# Hidden-Subspace $1$-Private Repair Scheme for Reed–Solomon Codes

This module formalizes Section III.B (*A Hidden-Subspace Private Repair Scheme*, including
Lemmas 1–2, Construction I, Theorem 1, Example 1 / Figure 1, and the non-$2$-privacy remark) of
Kruglik, Kiah, Dau, and Yaakobi, *"Private Repair of a Single Erasure in Reed-Solomon Codes"*
(`arXiv:2405.06583v1`), under standard Lean axioms:

1. **Injectivity and Surjectivity of the Subspace-Polynomial Image Map**:
   - Lemma 1 (`subspacePolynomialRange_injective`, `subspacePolynomialRange_ne_of_ne`): distinct
     $m$-dimensional $B$-subspaces $W, W' \le K$ have distinct $B$-linear subspace-polynomial
     images $\mathrm{Im}(L_W) \neq \mathrm{Im}(L_{W'})$, proved via polynomial composition of
     $L_U \circ L_W$ and $L_U \circ L_{W'}$ with $U = \mathrm{Im}(L_W)$.
   - Lemma 2 (`subspacePolynomialRangeEquiv`, `existsUnique_subspace_subspacePolynomialRange_eq`):
     every $([K : B] - m)$-dimensional $B$-subspace $V \le K$ ($m \le [K : B]$) is the image
     $\mathrm{Im}(L_W)$ of a unique $m$-dimensional $B$-subspace $W \le K$, proved via Gaussian
     $q$-binomial symmetry $\binom{\ell}{m}_q = \binom{\ell}{\ell - m}_q$.
2. **Construction I and Equivalence with Linearly Independent Tuples**:
   - Randomness space `HiddenSubspaceRand B K m` of pairs $(W, \chi)$ consisting of an
     $m$-dimensional $B$-subspace $W \le K$ and an ordered $B$-basis $\chi$ of $\mathrm{Im}(L_W)$,
     together with its canonical bijection `hiddenSubspaceRandEquivLinearIndependent` onto
     $B$-linearly independent $([K : B] - m)$-tuples in $K$ and equivalence between two-stage
     uniform sampling and `uniformPMF` (`hiddenSubspaceRand_twoStage_eq_uniformPMF`).
   - Protocol `hiddenSubspaceScheme` and Theorem 1 (`theorem_hidden_subspace_private_repair`):
     when $m \le [K : B]$ and $|B|^m \le |I| - k$, Construction I is deterministic-correct,
     $1$-private, and achieves download bandwidth $(|I| - 1)([K : B] - m)$.
3. **Example 1, Figure 1, and Failure of $t$-Privacy for $t \ge 2$**:
   - Systematic $[4, 2]_{\mathbb{F}_4}$ Reed–Solomon witness over $\mathbb{F}_2$
     (`example1_systematic_f4`, `example1_hidden_subspace_f4`) with bandwidth $3$ bits, unit
     Lagrange multipliers $\lambda_\alpha = 1$, explicit parity-node trace equations, and unique
     per-target basis scalar $\chi_\beta = q(\alpha - \beta)$.
   - Non-$2$-privacy (`hiddenSubspaceScheme_not_isTPrivate`, `hiddenSubspace_not_two_private`):
     for $n \ge 4$, $m < [K : B]$, and $t \ge 2$ (in particular $[4, 2]_{\mathbb{F}_4}$ at
     $m = 1, t = 2$), two colluding helper nodes uniquely isolate the erased coordinate from the
     query ratio.

## Main declarations

* `Papers.«arxiv-2405.06583».subspacePolynomialRange_injective`
* `Papers.«arxiv-2405.06583».subspacePolynomialRange_ne_of_ne`
* `Papers.«arxiv-2405.06583».subspacePolynomialRangeEquiv`
* `Papers.«arxiv-2405.06583».existsUnique_subspace_subspacePolynomialRange_eq`
* `Papers.«arxiv-2405.06583».HiddenSubspaceRand`
* `Papers.«arxiv-2405.06583».hiddenSubspaceRandEquivLinearIndependent`
* `Papers.«arxiv-2405.06583».hiddenSubspaceRand_twoStage_eq_uniformPMF`
* `Papers.«arxiv-2405.06583».hiddenSubspaceScheme`
* `Papers.«arxiv-2405.06583».isCorrect_hiddenSubspaceScheme`
* `Papers.«arxiv-2405.06583».isOnePrivate_hiddenSubspaceScheme`
* `Papers.«arxiv-2405.06583».theorem_hidden_subspace_private_repair`
* `Papers.«arxiv-2405.06583».hiddenSubspaceScheme_not_isTPrivate`
* `Papers.«arxiv-2405.06583».example1_systematic_f4`
* `Papers.«arxiv-2405.06583».example1_hidden_subspace_f4`
* `Papers.«arxiv-2405.06583».hiddenSubspace_not_two_private`

## Source correspondence

* `full_version.tex` (`arXiv:2405.06583v1`, Section III.B,
  lines 313–396, and Figure 1, lines 166–171):
  - Lemma 1 (`\label{lem:different_W_different_imLW}`, lines 320–327):
    `subspacePolynomialRange_injective`, `subspacePolynomialRange_ne_of_ne`.
  - Lemma 2 (`\label{lem:imLW}`, lines 329–348):
    `subspacePolynomialRangeEquiv`, `existsUnique_subspace_subspacePolynomialRange_eq`.
  - Construction I (`\label{construction:hidden_subspace}`, lines 362–372):
    `HiddenSubspaceRand`, `hiddenSubspaceRandEquivLinearIndependent`,
    `hiddenSubspaceRand_twoStage_eq_uniformPMF`, `hiddenSubspaceScheme`.
  - Theorem 1 (`\label{thm:hidden_subspace}`, lines 352–359):
    `isCorrect_hiddenSubspaceScheme`, `isOnePrivate_hiddenSubspaceScheme`,
    `theorem_hidden_subspace_private_repair`.
  - Example 1 & Figure 1 (`\label{ex:toy}`, `\label{fig:toy_example}`, lines 166–171, 377–393):
    `example1_systematic_f4`, `example1_hidden_subspace_f4`.
  - Non-$2$-privacy remark (line 395):
    `hiddenSubspaceScheme_not_isTPrivate`, `hiddenSubspace_not_two_private`.
-/

public section

open scoped ENNReal
open Polynomial TauCeti InformationTheory

namespace Papers.arxiv_2405_06583

/-! ### Section III.B.1: Lemmas 1 and 2 on Subspace-Polynomial Images -/

section SubspacePolynomialImageLemmas

private lemma isQLinearized_comp_sub {B K : Type*} [Field B] [Finite B] [Field K] [Algebra B K]
    {P : K[X]} (hP : P.IsQLinearized (Nat.card B)) (Q₁ Q₂ : K[X]) :
    P.comp (Q₁ - Q₂) = P.comp Q₁ - P.comp Q₂ := by
  have heval : ∀ Q : K[X], (P.map (C : K →+* K[X])).eval Q = P.comp Q := fun Q ↦ by
    rw [eval_map, comp_eq_aeval, aeval_def, algebraMap_eq]
  rw [← heval (Q₁ - Q₂), ← heval Q₁, ← heval Q₂]
  exact (hP.map (C : K →+* K[X])).eval_sub Q₁ Q₂

private lemma prod_X_sub_C_eq_comp_subspacePolynomial {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {W U : Submodule B K} {m : ℕ}
    (hW : Module.finrank B W = m)
    (hU_dim : Module.finrank B U = Module.finrank B K - m)
    (hWU : subspacePolynomialRange W ≤ U) :
    (∏ α : K, (X - C α : K[X])) = U.subspacePolynomial.comp W.subspacePolynomial := by
  classical
  have hm : m ≤ Module.finrank B K := hW ▸ Submodule.finrank_le W
  let prodK : K[X] := ∏ α : K, (X - C α)
  let compWU : K[X] := U.subspacePolynomial.comp W.subspacePolynomial
  have hprod_monic : prodK.Monic := monic_prod_of_monic _ _ fun α _ ↦ monic_X_sub_C α
  have hW_deg : W.subspacePolynomial.natDegree = Fintype.card B ^ m := by
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hW]
  have hU_deg : U.subspacePolynomial.natDegree =
      Fintype.card B ^ (Module.finrank B K - m) := by
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hU_dim]
  have hW_deg_ne : W.subspacePolynomial.natDegree ≠ 0 := by
    rw [hW_deg]
    exact (pow_pos Fintype.card_pos m).ne'
  have hcomp_monic : compWU.Monic :=
    (Submodule.monic_subspacePolynomial U).comp (Submodule.monic_subspacePolynomial W) hW_deg_ne
  have hcomp_deg : compWU.natDegree = Fintype.card K := by
    dsimp [compWU]
    rw [natDegree_comp, hU_deg, hW_deg, ← pow_add, Nat.sub_add_cancel hm,
      Module.card_eq_pow_finrank (K := B) (V := K)]
  have hprod_deg : prodK.natDegree = Fintype.card K := by
    simp [prodK]
  have hdvd : prodK ∣ compWU := by
    have hmult : prodK = ((Finset.univ : Finset K).val.map fun α : K ↦ X - C α).prod := by
      rw [← Finset.prod_eq_multiset_prod]
    rw [hmult, Multiset.prod_X_sub_C_dvd_iff_le_roots hcomp_monic.ne_zero,
      Multiset.le_iff_subset (Finset.nodup _)]
    intro α _
    rw [mem_roots hcomp_monic.ne_zero, IsRoot.def]
    dsimp [compWU]
    rw [eval_comp, Submodule.eval_subspacePolynomial_eq_zero_iff]
    exact hWU ((mem_subspacePolynomialRange W).mpr ⟨α, rfl⟩)
  exact (eq_of_monic_of_dvd_of_natDegree_le hprod_monic hcomp_monic hdvd
    (hcomp_deg.trans_le hprod_deg.ge)).symm

/-- **Lemma 1 (`\label{lem:different_W_different_imLW}`, injectivity form)**: if $W$ and $W'$ are
$m$-dimensional $B$-subspaces of a finite extension field $K / B$ satisfying
$\mathrm{Im}(L_W) = \mathrm{Im}(L_{W'})$, then $W = W'$. -/
theorem subspacePolynomialRange_injective {B K : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    {W W' : Submodule B K} {m : ℕ}
    (hW : Module.finrank B W = m) (hW' : Module.finrank B W' = m)
    (hrange : subspacePolynomialRange W = subspacePolynomialRange W') :
    W = W' := by
  let _ : Fintype K := Fintype.ofFinite K
  let U : Submodule B K := subspacePolynomialRange W
  have hU_dim : Module.finrank B U = Module.finrank B K - m := by
    dsimp [U]
    rw [finrank_subspacePolynomialRange, hW]
  have hcompW : (∏ α : K, (X - C α : K[X])) =
      U.subspacePolynomial.comp W.subspacePolynomial :=
    prod_X_sub_C_eq_comp_subspacePolynomial hW hU_dim le_rfl
  have hcompW' : (∏ α : K, (X - C α : K[X])) =
      U.subspacePolynomial.comp W'.subspacePolynomial :=
    prod_X_sub_C_eq_comp_subspacePolynomial hW' hU_dim (hrange.symm.le)
  have hcomp_eq :
      U.subspacePolynomial.comp W.subspacePolynomial -
        U.subspacePolynomial.comp W'.subspacePolynomial = 0 :=
    sub_eq_zero.mpr (hcompW.symm.trans hcompW')
  rw [← isQLinearized_comp_sub (Submodule.isQLinearized_subspacePolynomial U)] at hcomp_eq
  set Q : K[X] := W.subspacePolynomial - W'.subspacePolynomial
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hQ_lin : Q.IsQLinearized (Nat.card B) :=
      (Submodule.isQLinearized_subspacePolynomial W).sub
        (Submodule.isQLinearized_subspacePolynomial W')
    have hQ_c0 : Q.coeff 0 = 0 := hQ_lin.coeff_zero Finite.one_lt_card
    have hQ_deg_pos : 0 < Q.natDegree := by
      by_contra hdeg0
      have hdeg_eq : Q.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg0
      exact hQne ((eq_C_of_natDegree_eq_zero hdeg_eq).trans (by rw [hQ_c0, C_0]))
    have hU_deg_pos : 0 < U.subspacePolynomial.natDegree := by
      rw [Submodule.natDegree_subspacePolynomial]
      exact pow_pos Nat.card_pos _
    have hcomp_pos : 0 < (U.subspacePolynomial.comp Q).natDegree := by
      rw [natDegree_comp]
      exact Nat.mul_pos hU_deg_pos hQ_deg_pos
    rw [hcomp_eq, natDegree_zero] at hcomp_pos
    exact lt_irrefl 0 hcomp_pos
  have hpoly : W.subspacePolynomial = W'.subspacePolynomial := sub_eq_zero.mp hQ0
  ext x
  rw [← Submodule.eval_subspacePolynomial_eq_zero_iff,
    ← Submodule.eval_subspacePolynomial_eq_zero_iff, hpoly]

/-- **Lemma 1 (`\label{lem:different_W_different_imLW}`)**: two distinct $m$-dimensional
$B$-subspaces $W \neq W'$ of $K$ have distinct subspace-polynomial images
$\mathrm{Im}(L_W) \neq \mathrm{Im}(L_{W'})$. -/
theorem subspacePolynomialRange_ne_of_ne {B K : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    {W W' : Submodule B K} {m : ℕ}
    (hW : Module.finrank B W = m) (hW' : Module.finrank B W' = m)
    (hne : W ≠ W') :
    subspacePolynomialRange W ≠ subspacePolynomialRange W' := by
  exact fun h ↦ hne (subspacePolynomialRange_injective hW hW' h)

/-- Canonical bijection (`\label{lem:imLW}`) between $m$-dimensional $B$-subspaces $W \le K$ and
$([K : B] - m)$-dimensional $B$-subspaces $V \le K$ ($m \le [K : B]$) given by
$W \mapsto \mathrm{Im}(L_W)$. -/
noncomputable def subspacePolynomialRangeEquiv (B K : Type*)
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K) :
    {W : Submodule B K // Module.finrank B W = m} ≃
      {V : Submodule B K // Module.finrank B V = Module.finrank B K - m} :=
  let f : {W : Submodule B K // Module.finrank B W = m} →
      {V : Submodule B K // Module.finrank B V = Module.finrank B K - m} :=
    fun W ↦ ⟨subspacePolynomialRange W.1, by rw [finrank_subspacePolynomialRange, W.2]⟩
  Equiv.ofBijective f <| by
    classical
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro W₁ W₂ h
      exact Subtype.ext
        (subspacePolynomialRange_injective W₁.2 W₂.2 (congrArg Subtype.val h))
    · rw [Fintype.card_subtype, Fintype.card_subtype, Submodule.card_finrank_eq m,
        Submodule.card_finrank_eq (Module.finrank B K - m)]
      exact (qBinom_symm (Fintype.card B) hm).symm

/-- Submodule coercion formula for `subspacePolynomialRangeEquiv`. -/
@[simp]
theorem subspacePolynomialRangeEquiv_apply_coe {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K)
    (W : {W : Submodule B K // Module.finrank B W = m}) :
    (subspacePolynomialRangeEquiv B K hm W : Submodule B K) =
      subspacePolynomialRange W.1 := by rfl

/-- Left-inverse property of `subspacePolynomialRangeEquiv.symm` on the underlying subspace. -/
@[simp]
theorem subspacePolynomialRange_subspacePolynomialRangeEquiv_symm {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K)
    (V : {V : Submodule B K // Module.finrank B V = Module.finrank B K - m}) :
    subspacePolynomialRange ((subspacePolynomialRangeEquiv B K hm).symm V).1 = V.1 := by
  have h := (subspacePolynomialRangeEquiv B K hm).apply_symm_apply V
  exact congrArg Subtype.val h

/-- **Lemma 2 (`\label{lem:imLW}`)**: for every $([K : B] - m)$-dimensional $B$-subspace $V \le K$
(with $m \le [K : B]$), there exists a unique $m$-dimensional $B$-subspace $W \le K$ satisfying
$\mathrm{Im}(L_W) = V$. -/
theorem existsUnique_subspace_subspacePolynomialRange_eq {B K : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K)
    {V : Submodule B K} (hV : Module.finrank B V = Module.finrank B K - m) :
    ∃! W : {W : Submodule B K // Module.finrank B W = m},
      subspacePolynomialRange W.1 = V := by
  let _ : Fintype K := Fintype.ofFinite K
  let e := subspacePolynomialRangeEquiv B K hm
  refine ⟨e.symm ⟨V, hV⟩, ?_, fun W hW ↦ ?_⟩
  · exact subspacePolynomialRange_subspacePolynomialRangeEquiv_symm hm ⟨V, hV⟩
  · apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hW

end SubspacePolynomialImageLemmas

/-! ### Section III.B.2: Construction I (`hiddenSubspaceScheme`) and Theorem 1 -/

section HiddenSubspaceConstruction

/-- Randomness space for Construction I (`\label{construction:hidden_subspace}`), consisting of an
$m$-dimensional $B$-subspace $W \le K$ paired with an ordered $B$-basis
$\chi : \mathrm{Fin}([K : B] - m) \to \mathrm{Im}(L_W)$. -/
@[expose, reducible] def HiddenSubspaceRand (B K : Type*) [Field B] [Fintype B] [Field K]
    [Fintype K] [Algebra B K] (m : ℕ) : Type _ :=
  Σ W : {W : Submodule B K // Module.finrank B W = m},
    Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1)

/-- Definitional unfolding of `HiddenSubspaceRand`. -/
theorem hiddenSubspaceRand_def (B K : Type*) [Field B] [Fintype B] [Field K] [Fintype K]
    [Algebra B K] (m : ℕ) :
    HiddenSubspaceRand B K m =
      (Σ W : {W : Submodule B K // Module.finrank B W = m},
        Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1)) := by rfl

/-- Finite-type instance on `HiddenSubspaceRand B K m`. -/
noncomputable instance instFintypeHiddenSubspaceRand (B K : Type*)
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K] (m : ℕ) :
    Fintype (HiddenSubspaceRand B K m) :=
  let _ : ∀ W : {W : Submodule B K // Module.finrank B W = m},
      Finite (Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1)) :=
    fun _ ↦ Finite.of_injective (fun b i ↦ b i) fun _ _ h ↦
      Module.Basis.eq_of_apply_eq (congrFun h)
  let _ : ∀ W : {W : Submodule B K // Module.finrank B W = m},
      Fintype (Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1)) :=
    fun _ ↦ Fintype.ofFinite _
  Sigma.instFintype

/-- Canonical equivalence between Construction I randomness draws `(W, χ)` (`HiddenSubspaceRand`)
and $B$-linearly independent $([K : B] - m)$-tuples in $K$, established via Lemma 2. -/
noncomputable def hiddenSubspaceRandEquivLinearIndependent {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K) :
    HiddenSubspaceRand B K m ≃
      {η : Fin (Module.finrank B K - m) → K // LinearIndependent B η} where
  toFun r :=
    ⟨fun h ↦ (r.2 h : K),
      (LinearMap.linearIndependent_iff (subspacePolynomialRange r.1.1).subtype
        (Submodule.ker_subtype _)).mpr r.2.linearIndependent⟩
  invFun η :=
    let V : Submodule B K := Submodule.span B (Set.range η.1)
    have hV : Module.finrank B V = Module.finrank B K - m := by
      dsimp [V]
      rw [finrank_span_eq_card η.2, Fintype.card_fin]
    let W := (subspacePolynomialRangeEquiv B K hm).symm ⟨V, hV⟩
    have hWV : subspacePolynomialRange W.1 = V :=
      subspacePolynomialRange_subspacePolynomialRangeEquiv_symm hm ⟨V, hV⟩
    ⟨W, (Module.Basis.span η.2).map (LinearEquiv.ofEq V (subspacePolynomialRange W.1) hWV.symm)⟩
  left_inv r := by
    rcases r with ⟨W, χ⟩
    let η : Fin (Module.finrank B K - m) → K := fun h ↦ (χ h : K)
    have hη : LinearIndependent B η :=
      (LinearMap.linearIndependent_iff (subspacePolynomialRange W.1).subtype
        (Submodule.ker_subtype _)).mpr χ.linearIndependent
    have hspan : Submodule.span B (Set.range η) = subspacePolynomialRange W.1 := by
      have hrange : Set.range η =
          (subspacePolynomialRange W.1).subtype '' Set.range χ := by
        rw [← Set.range_comp]
        rfl
      rw [hrange, ← Submodule.map_span, χ.span_eq, Submodule.map_subtype_top]
    have hV : Module.finrank B (Submodule.span B (Set.range η)) = Module.finrank B K - m := by
      rw [finrank_span_eq_card hη, Fintype.card_fin]
    have hW_eq :
        (subspacePolynomialRangeEquiv B K hm).symm ⟨Submodule.span B (Set.range η), hV⟩ = W := by
      apply (subspacePolynomialRangeEquiv B K hm).injective
      rw [(subspacePolynomialRangeEquiv B K hm).apply_symm_apply,
        Subtype.ext_iff, subspacePolynomialRangeEquiv_apply_coe]
      exact hspan
    have hheq : ∀ (W₁ W₂ : {W : Submodule B K // Module.finrank B W = m}) (hW₁₂ : W₁ = W₂)
        (b₁ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W₁.1))
        (b₂ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W₂.1)),
        (∀ h, (b₁ h : K) = (b₂ h : K)) → HEq b₁ b₂ := by
      rintro W₁ _ rfl b₁ b₂ hb
      exact heq_of_eq (Module.Basis.eq_of_apply_eq fun h ↦ Subtype.ext (hb h))
    dsimp only
    refine Sigma.ext hW_eq (hheq _ _ hW_eq _ _ fun h ↦ ?_)
    rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  right_inv η := by
    ext h
    simp [Module.Basis.span_apply]

/-- Coordinate coercion formula for `hiddenSubspaceRandEquivLinearIndependent`. -/
@[simp]
theorem hiddenSubspaceRandEquivLinearIndependent_apply_coe {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K)
    (r : HiddenSubspaceRand B K m) (h : Fin (Module.finrank B K - m)) :
    (hiddenSubspaceRandEquivLinearIndependent hm r).1 h = (r.2 h : K) := by rfl

/-- Whenever $m \le [K : B]$, the randomness space `HiddenSubspaceRand B K m` is nonempty. -/
theorem nonempty_hiddenSubspaceRand {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K) :
    Nonempty (HiddenSubspaceRand B K m) := by
  obtain ⟨W, -, hW⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule B K) (by simpa using hm)
  have hdim : Module.finrank B (subspacePolynomialRange W) = Module.finrank B K - m := by
    rw [finrank_subspacePolynomialRange, hW]
  exact ⟨⟨⟨W, hW⟩, Module.finBasisOfFinrankEq B (subspacePolynomialRange W) hdim⟩⟩

/-- Two-stage preparation equivalence for Construction I (`\label{construction:hidden_subspace}`):
selecting an $m$-dimensional subspace $W \le K$ uniformly at random and then selecting an ordered
$B$-basis $\chi$ of $\mathrm{Im}(L_W)$ uniformly at random induces `uniformPMF` on
`HiddenSubspaceRand B K m`. -/
theorem hiddenSubspaceRand_twoStage_eq_uniformPMF {B K : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    {m : ℕ} (hm : m ≤ Module.finrank B K) :
    let _ : Nonempty (HiddenSubspaceRand B K m) := nonempty_hiddenSubspaceRand hm
    let _ : Nonempty {W : Submodule B K // Module.finrank B W = m} :=
      ⟨(Classical.arbitrary (HiddenSubspaceRand B K m)).1⟩
    (∀ W : {W : Submodule B K // Module.finrank B W = m},
      Nonempty (Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1))) ∧
    ∀ (neB : ∀ W : {W : Submodule B K // Module.finrank B W = m},
        Nonempty (Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1)))
      (fB : ∀ W : {W : Submodule B K // Module.finrank B W = m},
        Fintype (Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1))),
      (uniformPMF {W : Submodule B K // Module.finrank B W = m}).bind
          (fun W ↦ (@uniformPMF _ (fB W) (neB W)).map (Sigma.mk W)) =
        uniformPMF (HiddenSubspaceRand B K m) := by
  classical
  let _ : Nonempty (HiddenSubspaceRand B K m) := nonempty_hiddenSubspaceRand hm
  let r₀ := Classical.arbitrary (HiddenSubspaceRand B K m)
  let _ : Nonempty {W : Submodule B K // Module.finrank B W = m} := ⟨r₀.1⟩
  have hneB : ∀ W : {W : Submodule B K // Module.finrank B W = m},
      Nonempty (Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1)) := by
    intro W
    have hdim : Module.finrank B (subspacePolynomialRange W.1) = Module.finrank B K - m := by
      rw [finrank_subspacePolynomialRange, W.2]
    exact ⟨Module.finBasisOfFinrankEq B (subspacePolynomialRange W.1) hdim⟩
  refine ⟨hneB, fun neB fB ↦ ?_⟩
  have hcard_eq : ∀ W : {W : Submodule B K // Module.finrank B W = m},
      @Fintype.card _ (fB W) = @Fintype.card _ (fB r₀.1) := by
    intro W
    have hdimW : Module.finrank B (subspacePolynomialRange W.1) =
        Module.finrank B (subspacePolynomialRange r₀.1.1) := by
      rw [finrank_subspacePolynomialRange, finrank_subspacePolynomialRange, W.2, r₀.1.2]
    let eLin := LinearEquiv.ofFinrankEq (subspacePolynomialRange W.1)
      (subspacePolynomialRange r₀.1.1) hdimW
    let eBas : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W.1) ≃
        Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange r₀.1.1) :=
      { toFun := fun b ↦ b.map eLin
        invFun := fun b ↦ b.map eLin.symm
        left_inv := fun b ↦ by ext i; simp
        right_inv := fun b ↦ by ext i; simp }
    exact @Fintype.card_congr _ _ (fB W) (fB r₀.1) eBas
  have hcard_tot : Fintype.card (HiddenSubspaceRand B K m) =
      Fintype.card {W : Submodule B K // Module.finrank B W = m} *
        @Fintype.card _ (fB r₀.1) := by
    let instSigma : Fintype (HiddenSubspaceRand B K m) := @Sigma.instFintype _ _ fB inferInstance
    rw [Subsingleton.elim (instFintypeHiddenSubspaceRand B K m) instSigma]
    rw [@Fintype.card_sigma _ _ inferInstance fB]
    simp_rw [hcard_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ext ⟨W, χ⟩
  rw [PMF.bind_apply, uniformPMF_apply]
  rw [tsum_eq_single W]
  · rw [uniformPMF_apply, PMF.map_apply, tsum_eq_single χ]
    · simp only [↓reduceIte, @uniformPMF_apply _ (fB W) (neB W), hcard_eq W, hcard_tot,
        Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · intro χ' hχ'
      have hne' : (Sigma.mk W χ : HiddenSubspaceRand B K m) ≠ Sigma.mk W χ' := by
        intro h
        cases h
        exact hχ' rfl
      simp [hne']
  · intro W' hW'
    simp [PMF.map_apply, hW'.symm]

/-- **Construction I (`\label{construction:hidden_subspace}`)**: the hidden-subspace randomized
repair scheme for $\mathrm{RS}(\mathcal{A}, k)$ over $K / B$, sampling $(W, \chi)$ uniformly from
`HiddenSubspaceRand B K m`, uploading queries
$\mathsf{Q}^{(\beta)}(\alpha_j) = \big(\frac{\lambda_{\alpha_j} \chi_h}{\alpha_j - \beta}\big)_h$,
and reconstructing $f(\beta)$ via `subspaceRepairRecover`. -/
@[expose] noncomputable def hiddenSubspaceScheme {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) (k : ℕ) {m : ℕ} (hm : m ≤ Module.finrank B K) :
    PrivateRepairScheme B K α k (Module.finrank B K - m) where
  Rand _ := HiddenSubspaceRand B K m
  randPMF _ :=
    let _ := nonempty_hiddenSubspaceRand hm
    uniformPMF (HiddenSubspaceRand B K m)
  query jStar r j := subspaceRepairQuery hα r.1.1 r.2 jStar j
  recover jStar r resp := subspaceRepairRecover hα r.1.1 u r.2 jStar resp

/-- Helper query evaluation formula for `hiddenSubspaceScheme`. -/
@[simp]
theorem hiddenSubspaceScheme_query {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) (k : ℕ) {m : ℕ} (hm : m ≤ Module.finrank B K)
    (jStar : ι) (r : HiddenSubspaceRand B K m) (j : {j : ι // j ≠ jStar})
    (h : Fin (Module.finrank B K - m)) :
    (hiddenSubspaceScheme hα u k hm).query jStar r j h =
      (r.2 h : K) * (grsNodalUnit hα j.1 : K) / (α j.1 - α jStar) := by
  change subspaceRepairQuery hα r.1.1 r.2 jStar j h = _
  rw [subspaceRepairQuery_apply]

/-- Recovery operator unfolding for `hiddenSubspaceScheme`. -/
@[simp]
theorem hiddenSubspaceScheme_recover {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) (k : ℕ) {m : ℕ} (hm : m ≤ Module.finrank B K)
    (jStar : ι) (r : HiddenSubspaceRand B K m)
    (resp : {j : ι // j ≠ jStar} → Fin (Module.finrank B K - m) → B) :
    (hiddenSubspaceScheme hα u k hm).recover jStar r resp =
      subspaceRepairRecover hα r.1.1 u r.2 jStar resp := by rfl

/-- Deterministic correctness of Construction I (`\label{thm:hidden_subspace}`): whenever
$|B|^m \le |I| - k$, `hiddenSubspaceScheme` recovers every erased codeword symbol from the helper
trace responses. -/
theorem isCorrect_hiddenSubspaceScheme {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) {k m : ℕ}
    (hm : m ≤ Module.finrank B K)
    (hk : Fintype.card B ^ m ≤ Fintype.card ι - k) :
    (hiddenSubspaceScheme hα u k hm).IsCorrect := by
  rw [PrivateRepairScheme.isCorrect_iff_degreeLT]
  intro jStar r _ f hf
  have hkW : Fintype.card B ^ Module.finrank B r.1.1 ≤ Fintype.card ι - k := by
    rw [r.1.2]
    exact hk
  have harg : (fun j ↦ helperResponse B ((hiddenSubspaceScheme hα u k hm).query jStar r j)
        (f.eval (α j.1))) =
      fun j h ↦
        Algebra.trace B K (subspaceRepairQuery hα r.1.1 r.2 jStar j h * f.eval (α j.1)) := by
    ext j h
    rw [helperResponse_apply]
    rfl
  change subspaceRepairRecover hα r.1.1 u r.2 jStar _ = f.eval (α jStar)
  rw [harg]
  exact (proposition_subspace_repair hα r.1.1 hkW u r.2 jStar hf).1

private lemma linearIndependent_mul_const_iff {B K ιV : Type*}
    [Field B] [Field K] [Algebra B K] {c : K} (hc : c ≠ 0) (v : ιV → K) :
    LinearIndependent B (fun i ↦ c * v i) ↔ LinearIndependent B v := by
  let φ : K ≃ₗ[B] K :=
    { toFun := fun x ↦ c * x
      map_add' := mul_add c
      map_smul' := fun b x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        ring
      invFun := fun x ↦ c⁻¹ * x
      left_inv := fun x ↦ by simp [hc]
      right_inv := fun x ↦ by simp [hc] }
  exact LinearMap.linearIndependent_iff φ.toLinearMap φ.ker

private lemma card_marginal_singleton_hiddenSubspaceScheme {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) (k : ℕ) {m : ℕ} (hm : m ≤ Module.finrank B K)
    (j₀ : ι) (qObs : ({j₀} : Finset ι) → Fin (Module.finrank B K - m) → K)
    (jStar : ι) (hjStar : jStar ∉ ({j₀} : Finset ι))
    [Decidable (LinearIndependent B (qObs ⟨j₀, Finset.mem_singleton_self j₀⟩))] :
    let S := hiddenSubspaceScheme hα u k hm
    let fR : Fintype (S.Rand jStar) := instFintypeHiddenSubspaceRand B K m
    (@Finset.filter (S.Rand jStar) (· ∈ S.marginalCoalitionEvent jStar hjStar qObs)
      (Classical.decPred _) (@Finset.univ _ fR)).card =
      if LinearIndependent B (qObs ⟨j₀, Finset.mem_singleton_self j₀⟩) then 1 else 0 := by
  classical
  dsimp only
  let S := hiddenSubspaceScheme hα u k hm
  let fR : Fintype (S.Rand jStar) := instFintypeHiddenSubspaceRand B K m
  let eRand : S.Rand jStar ≃ HiddenSubspaceRand B K m :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Finset.filter_congr_decidable]
  let q : Fin (Module.finrank B K - m) → K := qObs ⟨j₀, Finset.mem_singleton_self j₀⟩
  have hj₀ : j₀ ≠ jStar := fun h ↦ hjStar (Finset.mem_singleton.mpr h.symm)
  have hdiff : α j₀ - α jStar ≠ 0 := sub_ne_zero.mpr (hα.ne hj₀)
  have hlam : (grsNodalUnit hα j₀ : K) ≠ 0 := (grsNodalUnit hα j₀).ne_zero
  let c : K := (α j₀ - α jStar) / (grsNodalUnit hα j₀ : K)
  have hc : c ≠ 0 := div_ne_zero hdiff hlam
  have hmem_iff : ∀ r : S.Rand jStar,
      r ∈ S.marginalCoalitionEvent jStar hjStar qObs ↔
        (hiddenSubspaceRandEquivLinearIndependent hm (eRand r)).1 = fun h ↦ c * q h := by
    intro r
    rw [PrivateRepairScheme.mem_marginalCoalitionEvent]
    constructor
    · intro hr
      ext h
      have hu := congrFun (hr ⟨j₀, Finset.mem_singleton_self j₀⟩) h
      change subspaceRepairQuery hα (eRand r).1.1 (eRand r).2 jStar ⟨j₀, _⟩ h = q h at hu
      rw [subspaceRepairQuery_apply] at hu
      simp only [hiddenSubspaceRandEquivLinearIndependent_apply_coe, q, c] at hu ⊢
      calc ((eRand r).2 h : K)
          = (((eRand r).2 h : K) * (grsNodalUnit hα j₀ : K) / (α j₀ - α jStar)) *
              ((α j₀ - α jStar) / (grsNodalUnit hα j₀ : K)) := by
            field_simp [hdiff, hlam]
        _ = q h * ((α j₀ - α jStar) / (grsNodalUnit hα j₀ : K)) := by rw [hu]
        _ = (α j₀ - α jStar) / (grsNodalUnit hα j₀ : K) * q h := mul_comm _ _
    · intro hr ⟨uNode, huNode⟩
      have hu_eq : uNode = j₀ := Finset.mem_singleton.mp huNode
      subst hu_eq
      ext h
      have hr_h := congrFun hr h
      simp only [hiddenSubspaceRandEquivLinearIndependent_apply_coe, c, q] at hr_h
      change subspaceRepairQuery hα (eRand r).1.1 (eRand r).2 jStar ⟨uNode, _⟩ h = _
      rw [subspaceRepairQuery_apply, hr_h]
      field_simp [hdiff, hlam]
  by_cases hli : LinearIndependent B q
  · rw [ite_eq_left hli]
    have hli_cq : LinearIndependent B (fun h ↦ c * q h) :=
      (linearIndependent_mul_const_iff hc q).mpr hli
    let rStar : S.Rand jStar :=
      eRand.symm ((hiddenSubspaceRandEquivLinearIndependent hm).symm ⟨fun h ↦ c * q h, hli_cq⟩)
    have hfilter : (@Finset.filter (S.Rand jStar)
        (· ∈ S.marginalCoalitionEvent jStar hjStar qObs)
        (Classical.decPred _) (@Finset.univ _ fR)) = {rStar} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_singleton, hmem_iff]
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · apply eRand.injective
        apply (hiddenSubspaceRandEquivLinearIndependent hm).injective
        dsimp only [rStar]
        rw [eRand.apply_symm_apply,
          (hiddenSubspaceRandEquivLinearIndependent hm).apply_symm_apply]
        exact Subtype.ext hr.2
      · subst hr
        refine ⟨@Finset.mem_univ _ fR _, ?_⟩
        dsimp only [rStar]
        rw [eRand.apply_symm_apply]
        exact congrArg Subtype.val
          ((hiddenSubspaceRandEquivLinearIndependent hm).apply_symm_apply _)
    rw [Finset.filter_congr_decidable] at hfilter
    change (@Finset.filter (S.Rand jStar)
        (· ∈ S.marginalCoalitionEvent jStar hjStar qObs)
        (Classical.decPred _) (@Finset.univ _ fR)).card = 1
    rw [hfilter, Finset.card_singleton]
  · rw [ite_eq_right hli]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ hr ↦ ?_)
    have hcq : (hiddenSubspaceRandEquivLinearIndependent hm (eRand r)).1 = fun h ↦ c * q h :=
      (hmem_iff r).mp hr
    have hli_r := (hiddenSubspaceRandEquivLinearIndependent hm (eRand r)).2
    rw [hcq, linearIndependent_mul_const_iff hc] at hli_r
    exact hli hli_r

/-- $1$-privacy of Construction I (`\label{thm:hidden_subspace}`): against any single curious
helper node, every candidate erased node $j^* \neq j_0$ has identical posterior probability
$1 / (|I| - 1)$. -/
theorem isOnePrivate_hiddenSubspaceScheme {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) (k : ℕ) {m : ℕ} (hm : m ≤ Module.finrank B K) :
    (hiddenSubspaceScheme hα u k hm).IsTPrivate 1 := by
  classical
  let S := hiddenSubspaceScheme hα u k hm
  let neR : ∀ j : ι, Nonempty (S.Rand j) := fun _ ↦ nonempty_hiddenSubspaceRand hm
  let fR : ∀ j : ι, Fintype (S.Rand j) := fun _ ↦ instFintypeHiddenSubspaceRand B K m
  have hcard : ∀ j, @Fintype.card (S.Rand j) (fR j) = Fintype.card (HiddenSubspaceRand B K m) :=
    fun _ ↦ rfl
  have hunif : ∀ j, S.randPMF j = @uniformPMF (S.Rand j) (fR j) (neR j) := fun _ ↦ rfl
  rw [S.isTPrivate_iff_uniform_fiber_card_eq fR neR hcard hunif 1]
  intro J hJ qObs j₁ j₂ hj₁ hj₂
  rcases Nat.eq_zero_or_pos J.card with hcard0 | hcard_pos
  · obtain rfl : J = ∅ := Finset.card_eq_zero.mp hcard0
    have huniv₁ : S.marginalCoalitionEvent j₁ hj₁ qObs = Set.univ := by
      ext r
      simp
    have huniv₂ : S.marginalCoalitionEvent j₂ hj₂ qObs = Set.univ := by
      ext r
      simp
    simp [huniv₁, huniv₂, hcard]
  · have hcard1 : J.card = 1 := by omega
    obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [card_marginal_singleton_hiddenSubspaceScheme hα u k hm j₀ qObs j₁ hj₁,
      card_marginal_singleton_hiddenSubspaceScheme hα u k hm j₀ qObs j₂ hj₂]

/-- **Theorem 1 (`\label{thm:hidden_subspace}`)**: when $m \le [K : B]$ and $|B|^m \le |I| - k$,
the hidden-subspace protocol of Construction I (`hiddenSubspaceScheme`) is a
deterministic-correct, $1$-private repair scheme for $\mathrm{RS}(\mathcal{A}, k)$ with download
bandwidth $(|I| - 1)([K : B] - m)$ sub-symbols in $B$. -/
theorem theorem_hidden_subspace_private_repair {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) {k m : ℕ}
    (hm : m ≤ Module.finrank B K)
    (hk : Fintype.card B ^ m ≤ Fintype.card ι - k) :
    (hiddenSubspaceScheme hα u k hm).IsCorrect ∧
      (hiddenSubspaceScheme hα u k hm).IsTPrivate 1 ∧
      (hiddenSubspaceScheme hα u k hm).bandwidth =
        (Fintype.card ι - 1) * (Module.finrank B K - m) := by
  exact ⟨isCorrect_hiddenSubspaceScheme hα u hm hk,
    isOnePrivate_hiddenSubspaceScheme hα u k hm, PrivateRepairScheme.bandwidth_eq _⟩

end HiddenSubspaceConstruction

/-! ### Section III.B.3: Non-$2$-Privacy Remark and Example 1 / Figure 1 over $\mathbb{F}_4$ -/

section NonTwoPrivacyAndExample1

/-- **Non-$2$-privacy of the hidden-subspace scheme (`full_version.tex:395`)**: whenever
$|I| \ge 4$, $m < [K : B]$, and $t \ge 2$, `hiddenSubspaceScheme` is *not* $t$-private because any
two colluding helpers $j_1 \neq j_2$ can eliminate every false candidate target $b_2 \neq b_1$
outside $\{j_1, j_2\}$ from the ratio of their received query vectors. -/
theorem hiddenSubspaceScheme_not_isTPrivate {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (u : Module.Basis ιB B K) (k : ℕ) {m t : ℕ}
    (hm_lt : m < Module.finrank B K) (hn : 4 ≤ Fintype.card ι) (ht : 2 ≤ t) :
    ¬ (hiddenSubspaceScheme hα u k hm_lt.le).IsTPrivate t := by
  classical
  let S := hiddenSubspaceScheme hα u k hm_lt.le
  let neR : ∀ j : ι, Nonempty (S.Rand j) := fun _ ↦ nonempty_hiddenSubspaceRand hm_lt.le
  let fR : ∀ j : ι, Fintype (S.Rand j) := fun _ ↦ instFintypeHiddenSubspaceRand B K m
  have hcard : ∀ j, @Fintype.card (S.Rand j) (fR j) = Fintype.card (HiddenSubspaceRand B K m) :=
    fun _ ↦ rfl
  have hunif : ∀ j, S.randPMF j = @uniformPMF (S.Rand j) (fR j) (neR j) := fun _ ↦ rfl
  rw [S.isTPrivate_iff_uniform_fiber_card_eq fR neR hcard hunif t]
  intro hpriv
  let emb : Fin 4 ↪ ι :=
    (Fin.castLEEmb hn).trans (Fintype.equivFin ι).symm.toEmbedding
  let j₁ : ι := emb 0
  let j₂ : ι := emb 1
  let b₁ : ι := emb 2
  let b₂ : ι := emb 3
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by have := emb.injective h; omega
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ by have := emb.injective h; omega
  let J : Finset ι := {j₁, j₂}
  have hJ_card : J.card ≤ t := by
    rw [Finset.card_pair hj₁₂]
    exact ht
  have hb₁J : b₁ ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := emb.injective h; omega,
      fun h ↦ by have := emb.injective h; omega⟩
  have hb₂J : b₂ ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := emb.injective h; omega,
      fun h ↦ by have := emb.injective h; omega⟩
  obtain ⟨r₀⟩ := nonempty_hiddenSubspaceRand (B := B) (K := K) hm_lt.le
  let qObs : J → Fin (Module.finrank B K - m) → K :=
    fun uNode ↦ S.query b₁ r₀ ⟨uNode.1, fun h ↦ hb₁J (h ▸ uNode.2)⟩
  have hcard_eq := hpriv J hJ_card qObs b₁ b₂ hb₁J hb₂J
  let r₀' : S.Rand b₁ := r₀
  have hmem₁ : r₀' ∈ @Finset.filter (S.Rand b₁)
      (· ∈ S.marginalCoalitionEvent b₁ hb₁J qObs) (Classical.decPred _)
        (@Finset.univ _ (fR b₁)) := by
    rw [Finset.mem_filter]
    refine ⟨@Finset.mem_univ _ (fR b₁) r₀', ?_⟩
    rw [PrivateRepairScheme.mem_marginalCoalitionEvent]
    intro uNode
    rfl
  have hpos₁ : 0 < (@Finset.filter (S.Rand b₁)
      (· ∈ S.marginalCoalitionEvent b₁ hb₁J qObs) (Classical.decPred _)
        (@Finset.univ _ (fR b₁))).card :=
    Finset.card_pos.mpr ⟨r₀', hmem₁⟩
  rw [hcard_eq] at hpos₁
  obtain ⟨r', hr'⟩ := Finset.card_pos.mp hpos₁
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    PrivateRepairScheme.mem_marginalCoalitionEvent] at hr'
  let h₀ : Fin (Module.finrank B K - m) := ⟨0, Nat.sub_pos_of_lt hm_lt⟩
  have hq₁ := congrFun (hr' ⟨j₁, by simp [J]⟩) h₀
  have hq₂ := congrFun (hr' ⟨j₂, by simp [J]⟩) h₀
  change subspaceRepairQuery hα r'.1.1 r'.2 b₂ ⟨j₁, _⟩ h₀ =
    subspaceRepairQuery hα r₀.1.1 r₀.2 b₁ ⟨j₁, _⟩ h₀ at hq₁
  change subspaceRepairQuery hα r'.1.1 r'.2 b₂ ⟨j₂, _⟩ h₀ =
    subspaceRepairQuery hα r₀.1.1 r₀.2 b₁ ⟨j₂, _⟩ h₀ at hq₂
  rw [subspaceRepairQuery_apply, subspaceRepairQuery_apply] at hq₁ hq₂
  have hlam₁ : (grsNodalUnit hα j₁ : K) ≠ 0 := (grsNodalUnit hα j₁).ne_zero
  have hlam₂ : (grsNodalUnit hα j₂ : K) ≠ 0 := (grsNodalUnit hα j₂).ne_zero
  have hj₁b₁ : α j₁ - α b₁ ≠ 0 := sub_ne_zero.mpr (hα.ne fun h ↦ hb₁J (by simp [J, h]))
  have hj₁b₂ : α j₁ - α b₂ ≠ 0 := sub_ne_zero.mpr (hα.ne fun h ↦ hb₂J (by simp [J, h]))
  have hj₂b₁ : α j₂ - α b₁ ≠ 0 := sub_ne_zero.mpr (hα.ne fun h ↦ hb₁J (by simp [J, h]))
  have hj₂b₂ : α j₂ - α b₂ ≠ 0 := sub_ne_zero.mpr (hα.ne fun h ↦ hb₂J (by simp [J, h]))
  have hχ₀ : (r₀.2 h₀ : K) ≠ 0 := Subtype.coe_ne_coe.mpr (r₀.2.ne_zero h₀)
  have heq₁ : (r'.2 h₀ : K) * (α j₁ - α b₁) = (r₀.2 h₀ : K) * (α j₁ - α b₂) := by
    have hclear :
        (r'.2 h₀ : K) * (grsNodalUnit hα j₁ : K) / (α j₁ - α b₂) *
          ((α j₁ - α b₂) * (α j₁ - α b₁)) =
        (r₀.2 h₀ : K) * (grsNodalUnit hα j₁ : K) / (α j₁ - α b₁) *
          ((α j₁ - α b₂) * (α j₁ - α b₁)) := congrArg (· * ((α j₁ - α b₂) * (α j₁ - α b₁))) hq₁
    have hl :
        (r'.2 h₀ : K) * (grsNodalUnit hα j₁ : K) / (α j₁ - α b₂) *
          ((α j₁ - α b₂) * (α j₁ - α b₁)) =
        (grsNodalUnit hα j₁ : K) * ((r'.2 h₀ : K) * (α j₁ - α b₁)) := by
      field_simp [hj₁b₂]
    have hr :
        (r₀.2 h₀ : K) * (grsNodalUnit hα j₁ : K) / (α j₁ - α b₁) *
          ((α j₁ - α b₂) * (α j₁ - α b₁)) =
        (grsNodalUnit hα j₁ : K) * ((r₀.2 h₀ : K) * (α j₁ - α b₂)) := by
      field_simp [hj₁b₁]
    exact mul_left_cancel₀ hlam₁ (hl.symm.trans (hclear.trans hr))
  have heq₂ : (r'.2 h₀ : K) * (α j₂ - α b₁) = (r₀.2 h₀ : K) * (α j₂ - α b₂) := by
    have hclear :
        (r'.2 h₀ : K) * (grsNodalUnit hα j₂ : K) / (α j₂ - α b₂) *
          ((α j₂ - α b₂) * (α j₂ - α b₁)) =
        (r₀.2 h₀ : K) * (grsNodalUnit hα j₂ : K) / (α j₂ - α b₁) *
          ((α j₂ - α b₂) * (α j₂ - α b₁)) := congrArg (· * ((α j₂ - α b₂) * (α j₂ - α b₁))) hq₂
    have hl :
        (r'.2 h₀ : K) * (grsNodalUnit hα j₂ : K) / (α j₂ - α b₂) *
          ((α j₂ - α b₂) * (α j₂ - α b₁)) =
        (grsNodalUnit hα j₂ : K) * ((r'.2 h₀ : K) * (α j₂ - α b₁)) := by
      field_simp [hj₂b₂]
    have hr :
        (r₀.2 h₀ : K) * (grsNodalUnit hα j₂ : K) / (α j₂ - α b₁) *
          ((α j₂ - α b₂) * (α j₂ - α b₁)) =
        (grsNodalUnit hα j₂ : K) * ((r₀.2 h₀ : K) * (α j₂ - α b₂)) := by
      field_simp [hj₂b₁]
    exact mul_left_cancel₀ hlam₂ (hl.symm.trans (hclear.trans hr))
  have hχ' : (r'.2 h₀ : K) ≠ 0 := Subtype.coe_ne_coe.mpr (r'.2.ne_zero h₀)
  have hcross : (r₀.2 h₀ : K) * (r'.2 h₀ : K) *
      ((α j₁ - α j₂) * (α b₁ - α b₂)) = 0 := by
    linear_combination (r₀.2 h₀ : K) * (α j₂ - α b₂) * heq₁ -
      (r₀.2 h₀ : K) * (α j₁ - α b₂) * heq₂
  have hprod_ne : (r₀.2 h₀ : K) * (r'.2 h₀ : K) *
      ((α j₁ - α j₂) * (α b₁ - α b₂)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hχ₀ hχ')
      (mul_ne_zero (sub_ne_zero.mpr (hα.ne hj₁₂)) (sub_ne_zero.mpr (hα.ne hb₁₂)))
  exact hprod_ne hcross

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local finite-type instance on $\mathbb{F}_4 = \mathrm{GF}(2^2)$. -/
noncomputable local instance instFintypeGF22HiddenSubspace : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

private lemma exists_primitive_f4 :
    ∃ ξ : GaloisField 2 2, ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ ^ 2 + ξ + 1 = 0 := by
  classical
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2), ZMod.card, hfin]
    norm_num
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard]
    exact lt_of_le_of_lt (Finset.card_insert_le 0 {1}) (by simp)
  obtain ⟨ξ, -, hξ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hξ_not
  rcases hξ_not with ⟨hξ0, hξ1⟩
  have hpow4 : ξ ^ 4 = ξ := by
    have h := FiniteField.pow_card ξ
    rwa [hcard] at h
  have hfac : ξ * (ξ - 1) * (ξ ^ 2 + ξ + 1) = 0 := by
    calc ξ * (ξ - 1) * (ξ ^ 2 + ξ + 1)
        = ξ ^ 4 - ξ + 2 * (ξ ^ 2) - 2 * (ξ ^ 2) := by ring
      _ = 0 := by rw [hpow4, sub_self, zero_add, sub_self]
  have hmul_ne : ξ * (ξ - 1) ≠ 0 := mul_ne_zero hξ0 (sub_ne_zero.mpr hξ1)
  exact ⟨ξ, hξ0, hξ1, (mul_eq_zero.mp hfac).resolve_left hmul_ne⟩

private lemma char_two_add_self_f4 (x : GaloisField 2 2) : x + x = 0 := by
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

private lemma char_two_sub_eq_add_f4 (x y : GaloisField 2 2) : x - y = x + y := by
  apply sub_eq_of_eq_add
  rw [add_assoc, char_two_add_self_f4, add_zero]

/-- **Example 1 & Figure 1 (`\label{ex:toy}`, `\label{fig:toy_example}`, systematic
$[4, 2]_{\mathbb{F}_4}$ encoding and trace response)**: over $\mathbb{B} = \mathbb{F}_2$
(`ZMod 2`) and $K = \mathbb{F}_4 = \{0, 1, \xi, \xi^2\}$ (`GaloisField 2 2`) with
$\xi^2 + \xi + 1 = 0$:
1. $(1, \xi)$ is an $\mathbb{F}_2$-basis of $\mathbb{F}_4$, and $\alpha = (0, 1, \xi, \xi^2)$ is a
   bijection $\mathrm{Fin}\, 4 \to \mathbb{F}_4$ whose GRS nodal multipliers are
   $\lambda_{\alpha_j} = 1$.
2. For $a = a_1 + a_2 \xi$ and $b = b_1 + b_2 \xi$, the systematic message polynomial
   $f_{a, b}(X) = a + (b - a)X \in \mathbb{F}_4[X]_{< 2}$ evaluates to $f_{a, b}(0) = a$,
   $f_{a, b}(1) = b$, $f_{a, b}(\xi) = (a_1 + a_2 + b_2) + (a_1 + b_1 + b_2)\xi$, and
   $f_{a, b}(\xi^2) = (a_2 + b_1 + b_2) + (a_1 + a_2 + b_1)\xi$.
3. At parity helper $\alpha_2 = \xi$, the query $q = \xi$ satisfies
   $\xi = \frac{\xi^2}{\xi - 0} = \frac{1}{\xi - 1} = \frac{\xi}{\xi - \xi^2}$ and produces the
   downloaded trace bit $\mathrm{Tr}_{\mathbb{F}_4 / \mathbb{F}_2}(\xi f_{a, b}(\xi)) =
   a_2 + b_1$. -/
theorem example1_systematic_f4 :
    ∃ (ξ : GaloisField 2 2) (u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2)),
      ξ ^ 2 + ξ + 1 = 0 ∧
      u 0 = 1 ∧ u 1 = ξ ∧
      let α : Fin 4 → GaloisField 2 2 := ![0, 1, ξ, ξ ^ 2]
      ∃ hα : Function.Injective α,
        (∀ j : Fin 4, (grsNodalUnit hα j : GaloisField 2 2) = 1) ∧
        (∀ a₁ a₂ b₁ b₂ : ZMod 2,
          let a : GaloisField 2 2 := a₁ • (1 : GaloisField 2 2) + a₂ • ξ
          let b : GaloisField 2 2 := b₁ • (1 : GaloisField 2 2) + b₂ • ξ
          let f : (GaloisField 2 2)[X] := C a + C (b - a) * X
          f ∈ Polynomial.degreeLT (GaloisField 2 2) 2 ∧
            f.eval 0 = a ∧ f.eval 1 = b ∧
            f.eval ξ = (a₁ + a₂ + b₂) • (1 : GaloisField 2 2) + (a₁ + b₁ + b₂) • ξ ∧
            f.eval (ξ ^ 2) = (a₂ + b₁ + b₂) • (1 : GaloisField 2 2) + (a₁ + a₂ + b₁) • ξ ∧
            Algebra.trace (ZMod 2) (GaloisField 2 2) (ξ * f.eval ξ) = a₂ + b₁) ∧
        (ξ = ξ ^ 2 / (ξ - 0) ∧ ξ = 1 / (ξ - 1) ∧ ξ = ξ / (ξ - ξ ^ 2)) := by
  classical
  obtain ⟨ξ, hξ0, hξ1, hξ_eq⟩ := exists_primitive_f4
  have hξ2 : ξ ^ 2 = 1 + ξ := by
    apply eq_of_sub_eq_zero
    rw [char_two_sub_eq_add_f4]
    linear_combination hξ_eq
  have hξ3 : ξ ^ 3 = 1 := by
    calc ξ ^ 3 = ξ * ξ ^ 2 := by ring
      _ = ξ * (1 + ξ) := by rw [hξ2]
      _ = ξ ^ 2 + ξ := by ring
      _ = 1 + (ξ + ξ) := by rw [hξ2]; ring
      _ = 1 := by rw [char_two_add_self_f4, add_zero]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hli : LinearIndependent (ZMod 2) (![1, ξ] : Fin 2 → GaloisField 2 2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • (1 : GaloisField 2 2) + g 1 • ξ = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_one : g 1 = 1 := (hz2 (g 1)).resolve_left hg1_ne
      rw [hg1_one, one_smul] at hsum
      rcases hz2 (g 0) with hg0_0 | hg0_1
      · rw [hg0_0, zero_smul, zero_add] at hsum
        exact hξ0 hsum
      · rw [hg0_1, one_smul] at hsum
        have h1ξ : (1 : GaloisField 2 2) = ξ := by
          have := congrArg (· + ξ) hsum
          simpa [add_assoc, char_two_add_self_f4] using this
        exact hξ1 h1ξ.symm
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hsum
      exact FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 2)
        (hsum.trans (map_zero _).symm)
    fin_cases i
    · exact hg0
    · exact hg1
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  let u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = ξ := by simp [u]
  let α : Fin 4 → GaloisField 2 2 := ![0, 1, ξ, ξ ^ 2]
  have hξ2_ne0 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  have hξ2_ne1 : ξ ^ 2 ≠ 1 := by
    intro h
    rw [hξ2] at h
    have : ξ = 0 := by
      have h' := congrArg ((1 : GaloisField 2 2) + ·) h
      simpa [← add_assoc, char_two_add_self_f4] using h'
    exact hξ0 this
  have hξ2_neξ : ξ ^ 2 ≠ ξ := by
    intro h
    rw [hξ2] at h
    have : (1 : GaloisField 2 2) = 0 := by
      have h' := congrArg (· + ξ) h
      simp [add_assoc, char_two_add_self_f4] at h'
    exact one_ne_zero this
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [α] at hij ⊢
    all_goals first | exact False.elim (one_ne_zero hij.symm) |
      exact False.elim (one_ne_zero hij) | exact False.elim (hξ0 hij.symm) |
      exact False.elim (hξ0 hij) | exact False.elim (hξ1 hij.symm) |
      exact False.elim (hξ1 hij) | exact False.elim (hξ2_ne0 hij.symm) |
      exact False.elim (hξ2_ne0 hij) | exact False.elim (hξ2_ne1 hij.symm) |
      exact False.elim (hξ2_ne1 hij) | exact False.elim (hξ2_neξ hij.symm) |
      exact False.elim (hξ2_neξ hij)
  have hnodal : ∀ j : Fin 4, (grsNodalUnit hα j : GaloisField 2 2) = 1 := by
    intro j
    suffices ((grsNodalUnit hα j : GaloisField 2 2))⁻¹ = 1 from inv_eq_one.mp this
    rw [grsNodalUnit_inv_eq_prod_sub]
    fin_cases j
    · change (∏ j ∈ Finset.univ.erase (0 : Fin 4), (α 0 - α j)) = 1
      have herase : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
      rw [herase]
      simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.prod_singleton, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        char_two_sub_eq_add_f4, zero_add]
      calc 1 * (ξ * ξ ^ 2) = ξ ^ 3 := by ring
        _ = 1 := hξ3
    · change (∏ j ∈ Finset.univ.erase (1 : Fin 4), (α 1 - α j)) = 1
      have herase : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
      rw [herase]
      simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.prod_singleton, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        char_two_sub_eq_add_f4, add_zero]
      rw [hξ2, ← add_assoc, char_two_add_self_f4, zero_add, ← hξ2]
      calc 1 * (ξ ^ 2 * ξ) = ξ ^ 3 := by ring
        _ = 1 := hξ3
    · change (∏ j ∈ Finset.univ.erase (2 : Fin 4), (α 2 - α j)) = 1
      have herase : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
      rw [herase]
      simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.prod_singleton, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        char_two_sub_eq_add_f4, add_zero]
      have h1 : ξ + 1 = ξ ^ 2 := by rw [hξ2, add_comm]
      have h2 : ξ + ξ ^ 2 = 1 := by
        rw [hξ2, add_comm (1 : GaloisField 2 2) ξ, ← add_assoc, char_two_add_self_f4, zero_add]
      rw [h1, h2, mul_one]
      calc ξ * ξ ^ 2 = ξ ^ 3 := by ring
        _ = 1 := hξ3
    · change (∏ j ∈ Finset.univ.erase (3 : Fin 4), (α 3 - α j)) = 1
      have herase : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
      rw [herase]
      simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.prod_singleton, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        char_two_sub_eq_add_f4, add_zero]
      have h1 : ξ ^ 2 + 1 = ξ := by
        rw [hξ2, add_comm (1 : GaloisField 2 2) ξ, add_assoc, char_two_add_self_f4, add_zero]
      have h2 : ξ ^ 2 + ξ = 1 := by
        rw [hξ2, add_assoc, char_two_add_self_f4, add_zero]
      rw [h1, h2, mul_one]
      calc ξ ^ 2 * ξ = ξ ^ 3 := by ring
        _ = 1 := hξ3
  have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 := by
    have h := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 2) 1
    rw [map_one, hfin] at h
    exact h.trans (by decide)
  have htrξ : Algebra.trace (ZMod 2) (GaloisField 2 2) ξ = 1 := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace (ZMod 2) u, Matrix.trace]
    simp only [Fin.sum_univ_two, Matrix.diag_apply, LinearMap.toMatrix_apply,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one, hu0, hu1]
    have hrepr_ξ : u.repr ξ = Finsupp.single 1 1 := by
      apply u.repr.symm.injective
      simp [hu1]
    have hrepr_ξ2 : u.repr (ξ * ξ) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      apply u.repr.symm.injective
      have hsq : ξ * ξ = (1 : ZMod 2) • u 0 + (1 : ZMod 2) • u 1 := by
        rw [one_smul, one_smul, hu0, hu1, ← sq, hξ2]
      rw [hsq, map_add]
      simp
    rw [hrepr_ξ, hrepr_ξ2]
    simp
  have htrξ2 : Algebra.trace (ZMod 2) (GaloisField 2 2) (ξ ^ 2) = 1 := by
    rw [hξ2, map_add, htr1, htrξ, zero_add]
  have hcharZ2 : ∀ c : ZMod 2, c + c = 0 := fun c ↦ by fin_cases c <;> decide
  refine ⟨ξ, u, hξ_eq, hu0, hu1, hα, hnodal, fun a₁ a₂ b₁ b₂ ↦ ?_, ?_⟩
  · dsimp only
    set a : GaloisField 2 2 := a₁ • (1 : GaloisField 2 2) + a₂ • ξ
    set b : GaloisField 2 2 := b₁ • (1 : GaloisField 2 2) + b₂ • ξ
    set f : (GaloisField 2 2)[X] := C a + C (b - a) * X
    have hf_deg : f ∈ Polynomial.degreeLT (GaloisField 2 2) 2 := by
      rw [mem_degreeLT]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact degree_C_lt.trans (by norm_num)
      · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    have hf0 : f.eval 0 = a := by simp [f]
    have hf1 : f.eval 1 = b := by simp [f]
    have hba : b - a = (a₁ + b₁) • (1 : GaloisField 2 2) + (a₂ + b₂) • ξ := by
      dsimp [a, b]
      rw [char_two_sub_eq_add_f4]
      simp only [add_smul]
      abel
    have hfξ : f.eval ξ =
        (a₁ + a₂ + b₂) • (1 : GaloisField 2 2) + (a₁ + b₁ + b₂) • ξ := by
      simp only [f, a, eval_add, eval_C, eval_mul, eval_X, hba]
      simp only [Algebra.smul_def, map_add, mul_one]
      calc (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
            algebraMap (ZMod 2) (GaloisField 2 2) a₂ * ξ) +
            (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
              algebraMap (ZMod 2) (GaloisField 2 2) b₁ +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₂) * ξ) * ξ
          = algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
              algebraMap (ZMod 2) (GaloisField 2 2) a₂ * ξ +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₁) * ξ +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₂) * ξ ^ 2 := by ring
        _ = (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
              algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
              algebraMap (ZMod 2) (GaloisField 2 2) b₂) +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₁ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₂ +
                algebraMap (ZMod 2) (GaloisField 2 2) (a₂ + a₂)) * ξ := by
            rw [hξ2, map_add]
            ring
        _ = _ := by
            rw [hcharZ2 a₂, map_zero, add_zero]
    have hfξ2 : f.eval (ξ ^ 2) =
        (a₂ + b₁ + b₂) • (1 : GaloisField 2 2) + (a₁ + a₂ + b₁) • ξ := by
      simp only [f, a, eval_add, eval_C, eval_mul, eval_X, hba]
      simp only [Algebra.smul_def, map_add, mul_one]
      have hξ3' : ξ * ξ ^ 2 = 1 := by rw [← pow_succ', hξ3]
      calc (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
            algebraMap (ZMod 2) (GaloisField 2 2) a₂ * ξ) +
            (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
              algebraMap (ZMod 2) (GaloisField 2 2) b₁ +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₂) * ξ) * ξ ^ 2
          = algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
              algebraMap (ZMod 2) (GaloisField 2 2) a₂ * ξ +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₁) * ξ ^ 2 +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₂) * (ξ * ξ ^ 2) := by ring
        _ = (algebraMap (ZMod 2) (GaloisField 2 2) (a₁ + a₁) +
              algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
              algebraMap (ZMod 2) (GaloisField 2 2) b₁ +
              algebraMap (ZMod 2) (GaloisField 2 2) b₂) +
              (algebraMap (ZMod 2) (GaloisField 2 2) a₁ +
                algebraMap (ZMod 2) (GaloisField 2 2) a₂ +
                algebraMap (ZMod 2) (GaloisField 2 2) b₁) * ξ := by
            rw [hξ3', hξ2, map_add]
            ring
        _ = _ := by
            rw [hcharZ2 a₁, map_zero, zero_add]
    have htr_fξ : Algebra.trace (ZMod 2) (GaloisField 2 2) (ξ * f.eval ξ) = a₂ + b₁ := by
      have hexp : ξ * f.eval ξ =
          (a₁ + a₂ + b₂) • ξ + (a₁ + b₁ + b₂) • ξ ^ 2 := by
        rw [hfξ]
        simp only [Algebra.smul_def]
        ring
      calc Algebra.trace (ZMod 2) (GaloisField 2 2) (ξ * f.eval ξ)
          = Algebra.trace (ZMod 2) (GaloisField 2 2)
              ((a₁ + a₂ + b₂) • ξ + (a₁ + b₁ + b₂) • ξ ^ 2) := by rw [hexp]
        _ = (a₁ + a₂ + b₂) * Algebra.trace (ZMod 2) (GaloisField 2 2) ξ +
              (a₁ + b₁ + b₂) * Algebra.trace (ZMod 2) (GaloisField 2 2) (ξ ^ 2) := by
            rw [map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
        _ = (a₁ + a₁) + (b₂ + b₂) + (a₂ + b₁) := by
            rw [htrξ, htrξ2, mul_one, mul_one]
            ring
        _ = a₂ + b₁ := by rw [hcharZ2 a₁, hcharZ2 b₂, zero_add, zero_add]
    exact ⟨hf_deg, hf0, hf1, hfξ, hfξ2, htr_fξ⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [sub_zero, sq, mul_div_cancel_right₀ ξ hξ0]
    · have hsub1 : ξ - 1 = ξ ^ 2 := by rw [char_two_sub_eq_add_f4, hξ2, add_comm]
      have hξ2_ne : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
      rw [hsub1, eq_div_iff hξ2_ne]
      calc ξ * ξ ^ 2 = ξ ^ 3 := by ring
        _ = 1 := hξ3
    · have hsub2 : ξ - ξ ^ 2 = 1 := by
        rw [char_two_sub_eq_add_f4, hξ2, add_comm (1 : GaloisField 2 2) ξ,
          ← add_assoc, char_two_add_self_f4, zero_add]
      rw [hsub2, div_one]

/-- **Example 1 (`\label{ex:toy}`, $1$-private hidden-subspace scheme on
$[4, 2]_{\mathbb{F}_4}$)**: instantiating Construction I (`hiddenSubspaceScheme`) over
$B = \mathbb{F}_2$ (`ZMod 2`) and $K = \mathbb{F}_4$ (`GaloisField 2 2`) at $n = 4$, $k = 2$,
$m = 1$ yields a deterministic-correct, $1$-private repair scheme of download bandwidth $3$ bits,
where for every helper node $\alpha_j$ and every nonzero observed query
$q \in \mathbb{F}_4^\times$, each of the $3$ candidate erased targets $j^* \neq j$ has a unique
randomness state $(W, \chi)$ (with $\chi_0 = q(\alpha_j - \alpha_{j^*}) \neq 0$) producing
query $q$. -/
theorem example1_hidden_subspace_f4 :
    ∃ (α : Fin 4 → GaloisField 2 2) (hα : Function.Injective α)
      (u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2))
      (hm : 1 ≤ Module.finrank (ZMod 2) (GaloisField 2 2)),
      let S := hiddenSubspaceScheme hα u 2 hm
      S.IsCorrect ∧
        S.IsTPrivate 1 ∧
        S.bandwidth = 3 ∧
        (∀ a b : GaloisField 2 2,
          let f : (GaloisField 2 2)[X] := C a + C (b - a) * X
          f.eval (α 0) = a ∧ f.eval (α 1) = b) ∧
        ∀ (j jStar : Fin 4) (hj : j ≠ jStar) (q : GaloisField 2 2), q ≠ 0 →
          ∃! r : HiddenSubspaceRand (ZMod 2) (GaloisField 2 2) 1,
            ∀ h : Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1),
              S.query jStar r ⟨j, hj⟩ h = q ∧
                (r.2 h : GaloisField 2 2) = q * (α j - α jStar) := by
  classical
  obtain ⟨ξ, u, _, _, _, hα, hnodal, _, _⟩ := example1_systematic_f4
  let α : Fin 4 → GaloisField 2 2 := ![0, 1, ξ, ξ ^ 2]
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hm : 1 ≤ Module.finrank (ZMod 2) (GaloisField 2 2) := by omega
  have hk : Fintype.card (ZMod 2) ^ 1 ≤ Fintype.card (Fin 4) - 2 := by
    rw [ZMod.card, Fintype.card_fin]
    norm_num
  obtain ⟨hcorr, hpriv, hbw⟩ := theorem_hidden_subspace_private_repair hα u hm hk
  have hbw3 : (hiddenSubspaceScheme hα u 2 hm).bandwidth = 3 := by
    rw [hbw, Fintype.card_fin, hfin]
  refine ⟨α, hα, u, hm, hcorr, hpriv, hbw3, fun a b ↦ by simp [α], ?_⟩
  intro j jStar hj q hq
  have hdiff : α j - α jStar ≠ 0 := sub_ne_zero.mpr (hα.ne hj)
  have hχ_ne : q * (α j - α jStar) ≠ 0 := mul_ne_zero hq hdiff
  have hsub1 : Module.finrank (ZMod 2) (GaloisField 2 2) - 1 = 1 := by omega
  let η : Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1) → GaloisField 2 2 :=
    fun _ ↦ q * (α j - α jStar)
  have hli_η : LinearIndependent (ZMod 2) η := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have _ : Subsingleton (Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1)) := by
      rw [hsub1]
      infer_instance
    have hsum : g i • η i = 0 := by
      rw [Fintype.sum_subsingleton _ i] at hg
      exact hg
    rcases smul_eq_zero.mp hsum with hgi | hηi
    · exact hgi
    · exact False.elim (hχ_ne hηi)
  let rStar := (hiddenSubspaceRandEquivLinearIndependent hm).symm ⟨η, hli_η⟩
  refine ⟨rStar, ?_, ?_⟩
  · intro h
    have hr_val : (rStar.2 h : GaloisField 2 2) = q * (α j - α jStar) :=
      congrFun (congrArg Subtype.val
        ((hiddenSubspaceRandEquivLinearIndependent hm).apply_symm_apply ⟨η, hli_η⟩)) h
    refine ⟨?_, hr_val⟩
    change subspaceRepairQuery hα rStar.1.1 rStar.2 jStar ⟨j, hj⟩ h = q
    rw [subspaceRepairQuery_apply, hnodal j, mul_one, hr_val, mul_div_cancel_right₀ q hdiff]
  · intro r hr
    apply (hiddenSubspaceRandEquivLinearIndependent hm).injective
    rw [(hiddenSubspaceRandEquivLinearIndependent hm).apply_symm_apply]
    ext h
    exact (hr h).2

/-- **Failure of $2$-privacy on $[4, 2]_{\mathbb{F}_4}$ (`full_version.tex:395`)**: on the
$[4, 2]_{\mathbb{F}_4}$ Reed–Solomon code over $\mathbb{F}_2$ with $m = 1$, Construction I is not
$2$-private. -/
theorem hiddenSubspace_not_two_private {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    {α : Fin 4 → GaloisField 2 2} (hα : Function.Injective α)
    (u : Module.Basis ιB (ZMod 2) (GaloisField 2 2))
    (hm : 1 ≤ Module.finrank (ZMod 2) (GaloisField 2 2)) :
    ¬ (hiddenSubspaceScheme hα u 2 hm).IsTPrivate 2 := by
  have hm_lt : 1 < Module.finrank (ZMod 2) (GaloisField 2 2) := by
    rw [GaloisField.finrank 2 (by decide)]
    omega
  exact hiddenSubspaceScheme_not_isTPrivate hα u 2 hm_lt (by simp) (le_refl 2)

end NonTwoPrivacyAndExample1

end Papers.arxiv_2405_06583
