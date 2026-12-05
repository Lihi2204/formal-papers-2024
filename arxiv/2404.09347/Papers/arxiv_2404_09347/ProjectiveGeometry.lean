module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.Combinatorics.Matroid.Simplification
public import Mathlib.Algebra.Field.Rat

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Papers.arxiv_2404_09347.MatroidMain
import Papers.arxiv_2404_09347.TutteConvolution

/-!
# Projective Geometry Matroids $PG(n - 1, q)$: Dual Characteristic and Tutte Polynomials

Formalizes the finite projective geometry matroid part of Section 2.2, Mphako's Tutte polynomial
formula in Section 3.3, and the geometric cocircuit and Pascal-triangle major-coefficient analysis
in Section 3.4 of E. Yu. Lerner, *Matroid variant of Matiyasevich formula and its application*
(`arXiv:2404.09347`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09347.projGeomMatroid_fin_fun_rank`,
  `Papers.arxiv_2404_09347.projGeomMatroid_ncard_ground_eq_qBinom`,
  `Papers.arxiv_2404_09347.projGeomMatroid_ncard_ground_eq_div`,
  `Papers.arxiv_2404_09347.qBinom_mul_prod_eq_prod`,
  `Papers.arxiv_2404_09347.qBinom_cast_eq_prod_div_prod`: rank and ground-set cardinality of
  $PG(n - 1, q)$, together with the multiplicative product identities for Gaussian $q$-binomial
  coefficients $\binom{n}{k}_q$.
- `Papers.arxiv_2404_09347.projGeomMatroidFlatOrderIso`,
  `Papers.arxiv_2404_09347.projGeomMatroid_ncard_of_isFlat`,
  `Papers.arxiv_2404_09347.ncard_isFlat_rk_projGeomMatroid`: order isomorphism between the flat
  lattice of `Matroid.projGeomMatroid K V` and `Submodule K V`, flat cardinality formula, and the
  $\binom{n}{k}_q$ enumeration of rank-$k$ flats in $PG(n - 1, q)$.
- `Papers.arxiv_2404_09347.projGeomMatroid_charPoly`,
  `Papers.arxiv_2404_09347.projGeomMatroid_contract_exists_isLoop_of_not_isFlat`,
  `Papers.arxiv_2404_09347.projGeomMatroid_contract_charPoly_of_not_isFlat`,
  `Papers.arxiv_2404_09347.projGeomMatroid_contract_simplification_isIso`,
  `Papers.arxiv_2404_09347.projGeomMatroid_contract_charPoly_of_isFlat`,
  `Papers.arxiv_2404_09347.not_isIso_projGeomMatroid_fano_contract_singleton`: characteristic
  polynomial of $PG(n - 1, q)$, loop vanishing for non-flat contractions, simplification
  isomorphism and characteristic polynomial for flat contractions, and the Fano parallel-class
  counterexample to unsimplified isomorphism.
- `Papers.arxiv_2404_09347.projGeomMatroid_dual_charPoly_mul_X_pow`,
  `Papers.arxiv_2404_09347.projGeomMatroid_dual_charPoly_eval`: polynomial and field-evaluation
  closed forms for the dual characteristic polynomial $\chi_{PG(n - 1, q)^*}$.
- `Papers.arxiv_2404_09347.sub_one_pow_mul_projGeomMatroid_tuttePoly`,
  `Papers.arxiv_2404_09347.aeval_projGeomMatroid_tuttePoly`,
  `Papers.arxiv_2404_09347.projGeomMatroid_tuttePoly_ne_printed_u_denom`: Mphako's Tutte
  polynomial formula for $PG(n - 1, q)$ in polynomial and repaired `1 / (v - 1)^n` division forms,
  together with a rational counterexample on $PG(1, 2)$ to the printed `1 / (u - 1)^n` prefactor.
- `Papers.arxiv_2404_09347.projGeomMatroid_isCocircuit_iff_exists_hyperplane_submodule`,
  `Papers.arxiv_2404_09347.projGeomMatroid_isCocircuit_ncard`,
  `Papers.arxiv_2404_09347.projGeomMatroid_dual_charPoly_major_coeff`,
  `Papers.arxiv_2404_09347.fano_dual_charPoly`,
  `Papers.arxiv_2404_09347.fano_dual_charPoly_coeff_two_ne_choose_three`: hyperplane-complement
  characterization and $q^{n - 1}$ cardinality of cocircuits of $PG(n - 1, q)$, signed Pascal
  binomiality of the $q^{n - 1} - 1$ leading coefficients of $\chi_{PG(n - 1, q)^*}$, the explicit
  dual Fano polynomial $\chi_{F_7^*}(X) = X^4 - 7 X^3 + 21 X^2 - 28 X + 13$, and the Fano
  counterexample to the printed final binomial index.

## Source correspondence

In `main.tex`:

- Section 2.2, lines 299–304: `projGeomMatroid_fin_fun_rank`,
  `projGeomMatroid_ncard_ground_eq_qBinom`, `projGeomMatroid_ncard_ground_eq_div`,
  `qBinom_mul_prod_eq_prod`, `qBinom_cast_eq_prod_div_prod`.
- Section 2.2, lines 305–309: `projGeomMatroidFlatOrderIso`,
  `projGeomMatroidFlatOrderIso_def`, `projGeomMatroidFlatOrderIso_apply`,
  `coe_projGeomMatroidFlatOrderIso_symm_apply`, `finrank_projGeomMatroidFlatOrderIso`,
  `projGeomMatroid_rk_symm_eq_finrank`, `projGeomMatroid_ncard_of_isFlat`,
  `ncard_isFlat_rk_projGeomMatroid`.
- Section 2.2, lines 310–319: `projGeomMatroid_charPoly`,
  `projGeomMatroid_contract_exists_isLoop_of_not_isFlat`,
  `projGeomMatroid_contract_charPoly_of_not_isFlat`,
  `projGeomMatroid_contract_simplification_isIso`, `projGeomMatroid_contract_charPoly_of_isFlat`,
  `not_isIso_projGeomMatroid_fano_contract_singleton`,
  `exists_fano_singleton_isFlat_not_contract_isIso`.
- Section 2.2, lines 320–326: `projGeomMatroid_dual_charPoly_mul_X_pow`,
  `projGeomMatroid_dual_charPoly_eval`.
- Section 2.2, lines 328–342: `projGeomMatroid_dual_charPoly_major_coeff`,
  `fano_dual_charPoly`, `fano_dual_charPoly_coeff_two`,
  `fano_dual_charPoly_coeff_two_ne_choose_three`.
- Section 3.3, lines 464–470: `sub_one_pow_mul_projGeomMatroid_tuttePoly`,
  `aeval_projGeomMatroid_tuttePoly`, `projGeomMatroid_tuttePoly_ne_printed_u_denom`.
- Section 3.4, lines 543–545: `projGeomMatroid_isCocircuit_iff_exists_hyperplane_submodule`,
  `projGeomMatroid_isCocircuit_ncard`.

## Formalization Notes

- Section 2.2, line 317 (`arXiv:2404.09347`): for a rank-$k$ flat $A$ of $PG(n - 1, q)$ with
  $1 \le k < n$, the contraction $PG(n - 1, q) / A$ has $\frac{q^n - q^k}{q - 1} =
  q^k \frac{q^{n - k} - 1}{q - 1}$ elements partitioned into parallel classes of size $q^k$, so it
  is isomorphic to $PG(n - k - 1, q)$ only after simplification
  (`not_isIso_projGeomMatroid_fano_contract_singleton`, repaired in
  `projGeomMatroid_contract_simplification_isIso`, while the characteristic polynomial identity on
  lines 317–319 holds directly in `projGeomMatroid_contract_charPoly_of_isFlat`).
- Section 2.2, line 335, `\label{concl5}` (`arXiv:2404.09347`): the last displayed major term is
  printed as $(-1)^{k - 1} \binom{N}{k} x^{N' - k + 1}$ instead of
  $(-1)^{k - 1} \binom{N}{k - 1} x^{N' - k + 1}$; on $F_7 = PG(2, 2)$ ($N = 7, N' = 4, k = 3$),
  the coefficient of $x^2$ is $21 = \binom{7}{2}$ (as printed on line 341) rather than
  $35 = \binom{7}{3}$ (`fano_dual_charPoly_coeff_two_ne_choose_three`, repaired in
  `projGeomMatroid_dual_charPoly_major_coeff`).
- Section 3.3, line 467, equation `\label{TPG}` (`arXiv:2404.09347`): the prefactor in front of
  Mphako's Tutte polynomial sum is printed as $\frac{1}{(u - 1)^n}$ instead of
  $\frac{1}{(v - 1)^n}$; on $PG(1, 2)$ at $(u, v) = (3, 2)$, $T_{PG(1, 2)}(3, 2) = 14$ whereas the
  printed formula with $\frac{1}{(u - 1)^2}$ evaluates to $\frac{7}{2}$
  (`projGeomMatroid_tuttePoly_ne_printed_u_denom`, repaired in
  `sub_one_pow_mul_projGeomMatroid_tuttePoly` and `aeval_projGeomMatroid_tuttePoly`).
-/

public section

open Set Function Submodule Matroid
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2404_09347

/-! ### 1. Cardinality and Gaussian Binomial Product Formula -/

section CardinalityAndGaussianProduct

private lemma qBinom_one_eq_pow_sub_one_div {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    qBinom q n 1 = (q ^ n - 1) / (q - 1) := by
  rw [← qBinom_one_right_mul_sub_one q n, Nat.mul_div_cancel _ (by omega)]

private lemma natCast_qBinom {R : Type*} [Semiring R] (q n k : ℕ) :
    ((qBinom q n k : ℕ) : R) = qBinom (q : R) n k := by
  simpa using (Nat.castRingHom R).map_qBinom q n k

/-- The matroid rank of `Matroid.projGeomMatroid K (Fin n → K)` equals `n`. -/
theorem projGeomMatroid_fin_fun_rank (K : Type*) [DivisionRing K] (n : ℕ) :
    (Matroid.projGeomMatroid K (Fin n → K)).rank = n := by
  rw [Matroid.projGeomMatroid_rank_eq_finrank, Module.finrank_fin_fun]

/-- Over a finite field `K`, the ground-set cardinality of
`Matroid.projGeomMatroid K (Fin n → K)` equals `qBinom (Fintype.card K) n 1`. -/
theorem projGeomMatroid_ncard_ground_eq_qBinom (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (Matroid.projGeomMatroid K (Fin n → K)).E.ncard = qBinom (Fintype.card K) n 1 := by
  rw [Matroid.projGeomMatroid_ncard_ground, Module.finrank_fin_fun]

/-- Over a finite field `K` of cardinality `q = Fintype.card K`, the ground-set cardinality of
`Matroid.projGeomMatroid K (Fin n → K)` equals `(q ^ n - 1) / (q - 1)`. -/
theorem projGeomMatroid_ncard_ground_eq_div (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (Matroid.projGeomMatroid K (Fin n → K)).E.ncard =
      (Fintype.card K ^ n - 1) / (Fintype.card K - 1) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [projGeomMatroid_ncard_ground_eq_qBinom, qBinom_one_eq_pow_sub_one_div hq]

/-- Multiplicative product identity for Gaussian $q$-binomial coefficients over any commutative
ring `R`:
$\binom{n}{k}_q \prod_{i = 0}^{k - 1} (q^{k - i} - 1) = \prod_{i = 0}^{k - 1} (q^{n - i} - 1)$. -/
theorem qBinom_mul_prod_eq_prod {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinom q n k * ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) =
      ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ' (fun i ↦ q ^ (k + 1 - i) - 1), Nat.sub_zero,
      Finset.prod_range_succ (fun i ↦ q ^ (n - i) - 1)]
    have hsub : (∏ i ∈ Finset.range k, (q ^ (k + 1 - (i + 1)) - 1)) =
        ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
    rw [hsub]
    calc qBinom q n (k + 1) * ((∏ i ∈ Finset.range k, (q ^ (k - i) - 1)) * (q ^ (k + 1) - 1))
        = (qBinom q n (k + 1) * (q ^ (k + 1) - 1)) *
            ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) := by ring
      _ = (qBinom q n k * (q ^ (n - k) - 1)) *
            ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) := by rw [qBinom_mul_pow_sub_one_ring]
      _ = (qBinom q n k * ∏ i ∈ Finset.range k, (q ^ (k - i) - 1)) *
            (q ^ (n - k) - 1) := by ring
      _ = (∏ i ∈ Finset.range k, (q ^ (n - i) - 1)) * (q ^ (n - k) - 1) := by rw [ih]

/-- Division form of the Gaussian $q$-binomial product formula over any characteristic-zero field
`F` for `2 ≤ q`:
$\binom{n}{k}_q = \frac{\prod_{i = 0}^{k - 1} (q^{n - i} - 1)}
  {\prod_{i = 0}^{k - 1} (q^{k - i} - 1)}$. -/
theorem qBinom_cast_eq_prod_div_prod {F : Type*} [Field F] [CharZero F] {q : ℕ} (hq : 2 ≤ q)
    (n k : ℕ) :
    (qBinom q n k : F) =
      (∏ i ∈ Finset.range k, ((q : F) ^ (n - i) - 1)) /
        ∏ i ∈ Finset.range k, ((q : F) ^ (k - i) - 1) := by
  have hden : ∏ i ∈ Finset.range k, ((q : F) ^ (k - i) - 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
    have hik : 1 ≤ k - i := by have := Finset.mem_range.mp hi; omega
    have hgt : 1 < q ^ (k - i) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
        _ ≤ q ^ (k - i) := Nat.pow_le_pow_right (by omega) hik
    intro hEq
    have hnat : ((q ^ (k - i) : ℕ) : F) = ((1 : ℕ) : F) := by simpa using hEq
    exact hgt.ne' (Nat.cast_inj.mp hnat)
  rw [eq_div_iff hden]
  exact qBinom_mul_prod_eq_prod (q : F) n k

end CardinalityAndGaussianProduct

/-! ### 2. Flats of $PG(V)$ and Subspace Bijection -/

section FlatsAndSubspaces

private lemma span_rep_setOf_mem_eq {K : Type*} [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (W : Submodule K V) :
    Submodule.span K (Projectivization.rep '' {p : ℙ K V | p.rep ∈ W}) = W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hvW ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩; exact hp
  · by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · let p : ℙ K V := Projectivization.mk K v hv
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
      have hpW : p.rep ∈ W := hc ▸ W.smul_mem c.val hvW
      have hp_span : p.rep ∈ Submodule.span K (Projectivization.rep '' {q : ℙ K V | q.rep ∈ W}) :=
        Submodule.subset_span ⟨p, hpW, rfl⟩
      have hv_eq : v = (c⁻¹ : Kˣ) • p.rep := by rw [← hc, inv_smul_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ (c⁻¹ : Kˣ).val hp_span

private lemma isFlat_setOf_rep_mem {K : Type*} [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (W : Submodule K V) :
    (Matroid.projGeomMatroid K V).IsFlat {p : ℙ K V | p.rep ∈ W} := by
  rw [Matroid.isFlat_iff_closure_eq, Matroid.projGeomMatroid_closure_eq, span_rep_setOf_mem_eq]

/-- Canonical order isomorphism between the bundled flats of `Matroid.projGeomMatroid K V` and the
`K`-submodules of `V`, sending `F` to `Submodule.span K (Projectivization.rep '' F)` with inverse
`W ↦ {p : ℙ K V | p.rep ∈ W}`. -/
@[expose] noncomputable def projGeomMatroidFlatOrderIso (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] :
    (Matroid.projGeomMatroid K V).Flat ≃o Submodule K V where
  toFun F := Submodule.span K (Projectivization.rep '' (F : Set (ℙ K V)))
  invFun W := ⟨{p : ℙ K V | p.rep ∈ W}, by exact isFlat_setOf_rep_mem W⟩
  left_inv F := by
    refine SetLike.coe_injective ?_
    change {p : ℙ K V | p.rep ∈ Submodule.span K (Projectivization.rep '' (F : Set (ℙ K V)))} =
      (F : Set (ℙ K V))
    rw [← Matroid.projGeomMatroid_closure_eq, F.closure_coe]
  right_inv W := by exact span_rep_setOf_mem_eq W
  map_rel_iff' {F₁ F₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.span_mono (image_mono h)⟩
    intro p hp
    have hp' : p.rep ∈ Submodule.span K (Projectivization.rep '' (F₁ : Set (ℙ K V))) :=
      Submodule.subset_span ⟨p, hp, rfl⟩
    have hp₂ : p ∈ (Matroid.projGeomMatroid K V).closure (F₂ : Set (ℙ K V)) :=
      Matroid.mem_projGeomMatroid_closure_iff.mpr (h hp')
    rwa [F₂.closure_coe] at hp₂

/-- Definitional unfolding of `projGeomMatroidFlatOrderIso`. -/
lemma projGeomMatroidFlatOrderIso_def (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] (F : (Matroid.projGeomMatroid K V).Flat) :
    projGeomMatroidFlatOrderIso K V F =
      Submodule.span K (Projectivization.rep '' (F : Set (ℙ K V))) := rfl

/-- Applying `projGeomMatroidFlatOrderIso` computes the `K`-span of projective representatives. -/
@[simp, grind =]
theorem projGeomMatroidFlatOrderIso_apply (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] (F : (Matroid.projGeomMatroid K V).Flat) :
    projGeomMatroidFlatOrderIso K V F =
      Submodule.span K (Projectivization.rep '' (F : Set (ℙ K V))) := rfl

/-- Underlying projective subset of `(projGeomMatroidFlatOrderIso K V).symm W`. -/
@[simp, norm_cast, grind =]
theorem coe_projGeomMatroidFlatOrderIso_symm_apply (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] (W : Submodule K V) :
    (((projGeomMatroidFlatOrderIso K V).symm W : (Matroid.projGeomMatroid K V).Flat) :
      Set (ℙ K V)) = {p : ℙ K V | p.rep ∈ W} := rfl

/-- Under `projGeomMatroidFlatOrderIso`, submodule `finrank` matches matroid flat rank `rk`. -/
theorem finrank_projGeomMatroidFlatOrderIso (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : (Matroid.projGeomMatroid K V).Flat) :
    Module.finrank K (projGeomMatroidFlatOrderIso K V F) =
      (Matroid.projGeomMatroid K V).rk (F : Set (ℙ K V)) :=
  (Matroid.projGeomMatroid_rk_eq_finrank K V (F : Set (ℙ K V))).symm

/-- Matroid rank of the projective flat associated to a submodule `W` equals `finrank K W`. -/
theorem projGeomMatroid_rk_symm_eq_finrank (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) :
    (Matroid.projGeomMatroid K V).rk
        (((projGeomMatroidFlatOrderIso K V).symm W : (Matroid.projGeomMatroid K V).Flat) :
          Set (ℙ K V)) = Module.finrank K W := by
  rw [← finrank_projGeomMatroidFlatOrderIso, (projGeomMatroidFlatOrderIso K V).apply_symm_apply]

/-- Over a finite field `K` of cardinality `q = Fintype.card K`, any flat `A` of
`Matroid.projGeomMatroid K V` of rank `k = rk A` has `(q ^ k - 1) / (q - 1)` points. -/
theorem projGeomMatroid_ncard_of_isFlat {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {A : Set (ℙ K V)}
    (hA : (Matroid.projGeomMatroid K V).IsFlat A) :
    A.ncard =
      (Fintype.card K ^ (Matroid.projGeomMatroid K V).rk A - 1) / (Fintype.card K - 1) := by
  let W : Submodule K V := Submodule.span K (Projectivization.rep '' A)
  have hAW : A = {p : ℙ K V | p.rep ∈ W} := by
    rw [← hA.closure, Matroid.projGeomMatroid_closure_eq]
  let emb : ℙ K W → ℙ K V := fun q ↦
    Projectivization.mk K (q.rep : V) (by simp [q.rep_ne_zero])
  have hemb_inj : Injective emb := fun q₁ q₂ hEq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hEq
    have hcW : c • q₂.rep = q₁.rep := Subtype.ext hc
    simpa only [Projectivization.mk_rep] using
      (Projectivization.mk_eq_mk_iff' K q₁.rep q₂.rep q₁.rep_ne_zero q₂.rep_ne_zero).mpr ⟨c, hcW⟩
  have hrange : Set.range emb = A := by
    rw [hAW]
    ext p
    simp only [mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (q.rep : V)
        (by simp [q.rep_ne_zero])
      exact hc ▸ W.smul_mem c.val q.rep.2
    · intro hpW
      have hw0 : (⟨p.rep, hpW⟩ : W) ≠ 0 := fun h0 ↦ p.rep_ne_zero (congr_arg Subtype.val h0)
      let q : ℙ K W := Projectivization.mk K (⟨p.rep, hpW⟩ : W) hw0
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (⟨p.rep, hpW⟩ : W) hw0
      refine ⟨q, ?_⟩
      have hcV : c • p.rep = (q.rep : V) := congr_arg Subtype.val hc
      have hmk : emb q = Projectivization.mk K p.rep p.rep_ne_zero :=
        (Projectivization.mk_eq_mk_iff' K (q.rep : V) p.rep
          (by simp [q.rep_ne_zero]) p.rep_ne_zero).mpr ⟨c, hcV⟩
      exact hmk.trans p.mk_rep
  have hncard : A.ncard = Nat.card (ℙ K W) := by
    rw [← hrange, ncard_range_of_injective hemb_inj]
  have hrk : (Matroid.projGeomMatroid K V).rk A = Module.finrank K W :=
    Matroid.projGeomMatroid_rk_eq_finrank K V A
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [hncard, hrk, Projectivization.card_of_finrank K W rfl, Nat.card_eq_fintype_card,
    ← qBinom_one_right, qBinom_one_eq_pow_sub_one_div hq]

/-- The number of rank-`k` flats in $PG(n - 1, q)$ (`Matroid.projGeomMatroid K (Fin n → K)`) equals
the Gaussian $q$-binomial coefficient `qBinom (Fintype.card K) n k`. -/
theorem ncard_isFlat_rk_projGeomMatroid (K : Type*) [Field K] [Fintype K] (n k : ℕ) :
    {A : Set (ℙ K (Fin n → K)) |
      (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A ∧
        (Matroid.projGeomMatroid K (Fin n → K)).rk A = k}.ncard =
      qBinom (Fintype.card K) n k := by
  let V := Fin n → K
  let M := Matroid.projGeomMatroid K V
  have hbij : BijOn (fun A : Set (ℙ K V) ↦ Submodule.span K (Projectivization.rep '' A))
      {A : Set (ℙ K V) | M.IsFlat A ∧ M.rk A = k}
      {W : Submodule K V | Module.finrank K W = k} := by
    refine ⟨fun A hA ↦ ?_, fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_, fun W hW ↦ ?_⟩
    · change Module.finrank K ↥(Submodule.span K (Projectivization.rep '' A)) = k
      rw [← Matroid.projGeomMatroid_rk_eq_finrank, hA.2]
    · dsimp only at hEq
      rw [← hA₁.1.closure, ← hA₂.1.closure, Matroid.projGeomMatroid_closure_eq,
        Matroid.projGeomMatroid_closure_eq, hEq]
    · let F := (projGeomMatroidFlatOrderIso K V).symm W
      refine ⟨(F : Set (ℙ K V)), ⟨F.isFlat, ?_⟩,
        (projGeomMatroidFlatOrderIso K V).apply_symm_apply W⟩
      rw [projGeomMatroid_rk_symm_eq_finrank]
      exact hW
  rw [hbij.ncard_eq, ← Nat.card_coe_set_eq]
  change Nat.card {W : Submodule K V // Module.finrank K W = k} = qBinom (Fintype.card K) n k
  rw [Submodule.natCard_finrank_eq k, Nat.card_eq_fintype_card, Module.finrank_fin_fun]

end FlatsAndSubspaces

/-! ### 3. Characteristic Polynomial and Contractions of $PG(n - 1, q)$ -/

section CharPolyAndContractions

private lemma natCard_linearMap_ker_ge (K : Type*) [Field K] [Fintype K] {n m : ℕ}
    (S : Submodule K (Fin n → K)) :
    Nat.card {f : (Fin n → K) →ₗ[K] (Fin m → K) // S ≤ LinearMap.ker f} =
      (Fintype.card K ^ m) ^ (n - Module.finrank K S) := by
  let Q := (Fin n → K) ⧸ S
  let r := Module.finrank K Q
  have hr : r = n - Module.finrank K S := by
    have h := Submodule.finrank_quotient_add_finrank S
    rw [Module.finrank_fin_fun] at h
    change Module.finrank K ((Fin n → K) ⧸ S) = n - Module.finrank K S
    omega
  let e₁ : (Q →ₗ[K] (Fin m → K)) ≃ {f : (Fin n → K) →ₗ[K] (Fin m → K) // S ≤ LinearMap.ker f} :=
    { toFun := fun g ↦ ⟨g.comp (Submodule.mkQ S), fun x hx ↦
        LinearMap.mem_ker.mpr (by
          rw [LinearMap.comp_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero])⟩
      invFun := fun f ↦ Submodule.liftQ S f.1 f.2
      left_inv := fun g ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
  let eQ : Q ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofFinrankEq Q (Fin r → K) (Module.finrank_fin_fun K).symm
  let bQ : Module.Basis (Fin r) K Q := (Pi.basisFun K (Fin r)).map eQ.symm
  let e₂ : (Q →ₗ[K] (Fin m → K)) ≃ (Fin r → (Fin m → K)) := (bQ.constr K).symm.toEquiv
  rw [Nat.card_congr (e₁.symm.trans e₂), Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card, hr]

private lemma natCard_injective_linearMap_fin (K : Type*) [Field K] [Fintype K] {n m : ℕ}
    (hnm : n ≤ m) :
    Nat.card {f : (Fin n → K) →ₗ[K] (Fin m → K) // Injective f} =
      ∏ i ∈ Finset.range n, (Fintype.card K ^ m - Fintype.card K ^ i) := by
  let b : Module.Basis (Fin n) K (Fin n → K) := Pi.basisFun K (Fin n)
  let e : {f : (Fin n → K) →ₗ[K] (Fin m → K) // Injective f} ≃
      {s : Fin n → (Fin m → K) // LinearIndependent K s} :=
    { toFun := fun f ↦ ⟨f.1 ∘ b,
        b.linearIndependent.map' f.1 (LinearMap.ker_eq_bot.mpr f.2)⟩
      invFun := fun s ↦ ⟨b.constr K s.1, by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker, ← b.sum_repr x, map_sum] at hx
        simp only [map_smul, Module.Basis.constr_basis] at hx
        have h0 := Fintype.linearIndependent_iff.mp s.2 (b.repr x) hx
        exact b.repr.injective (by ext i; simpa using h0 i)⟩
      left_inv := fun f ↦ Subtype.ext (b.ext fun i ↦ by simp)
      right_inv := fun s ↦ Subtype.ext (funext fun i ↦ by simp) }
  have hm : n ≤ Module.finrank K (Fin m → K) := by rwa [Module.finrank_fin_fun]
  have hcard := card_linearIndependent (K := K) (V := Fin m → K) hm
  rw [Module.finrank_fin_fun] at hcard
  rw [Nat.card_congr e, hcard, ← Fin.prod_univ_eq_prod_range]

/-- Characteristic polynomial of the finite projective geometry matroid $PG(n - 1, q)$:
$\chi_{PG(n - 1, q)}(X) = \prod_{i = 0}^{n - 1} (X - q^i)$. -/
theorem projGeomMatroid_charPoly (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (Matroid.projGeomMatroid K (Fin n → K)).charPoly =
      ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((Fintype.card K : ℤ) ^ i)) := by
  classical
  let q : ℕ := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let V := Fin n → K
  let M := Matroid.projGeomMatroid K V
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Injective (fun k : ℕ ↦ ((q : ℤ) ^ (n + k))) := fun k₁ k₂ hEq ↦ by
    have hEqNat : q ^ (n + k₁) = q ^ (n + k₂) :=
      Nat.cast_injective (R := ℤ) (by simpa only [Nat.cast_pow] using hEq)
    exact Nat.add_left_cancel (Nat.pow_right_injective hq hEqNat)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro x ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq]
  set m : ℕ := n + k
  have hnm : n ≤ m := Nat.le_add_right n k
  let W := Fin m → K
  let _ : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let _ : Fintype (V →ₗ[K] W) :=
    Fintype.ofEquiv (Fin n → W) ((Pi.basisFun K (Fin n)).constr K).toEquiv
  let E₀ : Finset (ℙ K V) := Finset.univ
  -- Evaluate LHS as subset sum over E₀.powerset
  have hlhs : M.charPoly.eval ((q : ℤ) ^ m) =
      ∑ A ∈ E₀.powerset, (-1 : ℤ) ^ A.card * ((q : ℤ) ^ m) ^ (n - M.rk (A : Set (ℙ K V))) := by
    have hbij : BijOn (fun A : Finset (ℙ K V) ↦ (A : Set (ℙ K V)))
        (E₀.powerset : Set (Finset (ℙ K V))) (𝒫 M.E) :=
      ⟨fun _ _ ↦ subset_univ _, Finset.coe_injective.injOn, fun B _ ↦
        ⟨B.toFinset, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.subset_univ _)),
          B.coe_toFinset⟩⟩
    change Polynomial.evalRingHom ((q : ℤ) ^ m) M.charPoly = _
    rw [charPoly_eq_finsum_powerset_ground, ← finsum_mem_eq_of_bijOn _ hbij (fun _ _ ↦ rfl),
      finsum_mem_coe_finset, map_sum, projGeomMatroid_fin_fun_rank K n]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Set.ncard_coe_finset]
    simp
  -- Double sum counting (f : V →ₗ[K] W, A ⊆ Z(f)) weighted by (-1)^|A|
  let D : ℤ := ∑ f : V →ₗ[K] W,
    ∑ A ∈ E₀.powerset, if ∀ p ∈ A, f p.rep = 0 then (-1 : ℤ) ^ A.card else 0
  -- First evaluation of D: swap sum to get LHS
  have hD_lhs : D = M.charPoly.eval ((q : ℤ) ^ m) := by
    dsimp only [D]
    rw [Finset.sum_comm, hlhs]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hS : ∀ f : V →ₗ[K] W,
        (∀ p ∈ A, f p.rep = 0) ↔
          Submodule.span K (Projectivization.rep '' (A : Set (ℙ K V))) ≤ LinearMap.ker f := by
      intro f
      rw [Submodule.span_le]
      constructor
      · rintro hf _ ⟨p, hp, rfl⟩; exact LinearMap.mem_ker.mpr (hf p hp)
      · intro hf p hp; exact LinearMap.mem_ker.mp (hf ⟨p, hp, rfl⟩)
    have hsum_f : (∑ f : V →ₗ[K] W,
        if ∀ p ∈ A, f p.rep = 0 then (-1 : ℤ) ^ A.card else 0) =
        (-1 : ℤ) ^ A.card *
          (Nat.card {f : V →ₗ[K] W //
            Submodule.span K (Projectivization.rep '' (A : Set (ℙ K V))) ≤
              LinearMap.ker f} : ℤ) := by
      simp_rw [hS]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [hsum_f, natCard_linearMap_ker_ge K, ← Matroid.projGeomMatroid_rk_eq_finrank]
    dsimp only [q]
    rw [Nat.cast_pow, Nat.cast_pow]
  -- Second evaluation of D: inner powerset sum vanishes unless Z(f) = ∅ (i.e. Injective f)
  have hD_rhs : D = ∏ i ∈ Finset.range n, ((q : ℤ) ^ m - (q : ℤ) ^ i) := by
    dsimp only [D]
    have hinner : ∀ f : V →ₗ[K] W,
        (∑ A ∈ E₀.powerset, if ∀ p ∈ A, f p.rep = 0 then (-1 : ℤ) ^ A.card else 0) =
          if Injective f then 1 else 0 := fun f ↦ by
      let Zf : Finset (ℙ K V) := E₀.filter (fun p ↦ f p.rep = 0)
      have hpow : E₀.powerset.filter (fun A ↦ ∀ p ∈ A, f p.rep = 0) = Zf.powerset := by
        ext A
        simp only [Zf, E₀, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        exact ⟨fun h p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h p hp⟩,
          fun h p hp ↦ (Finset.mem_filter.mp (h hp)).2⟩
      rw [← Finset.sum_filter, hpow]
      have hbin : ∑ A ∈ Zf.powerset, (-1 : ℤ) ^ A.card =
          ((-1 : ℤ) + 1) ^ Zf.card := by
        have h := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) (1 : ℤ) Zf
        simpa using h
      rw [hbin, neg_add_cancel, zero_pow_eq]
      have hinj_iff : Zf.card = 0 ↔ Injective f := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        simp only [Zf, E₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hno
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro v hv
          by_contra hv0
          let p : ℙ K V := Projectivization.mk K v hv0
          obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
          refine hno p ?_
          rw [← hc, Units.smul_def, f.map_smul, LinearMap.mem_ker.mp hv, smul_zero]
        · intro hf p hp
          exact p.rep_ne_zero (hf (hp.trans f.map_zero.symm))
      by_cases hf : Injective f
      · rw [ite_eq_left (hinj_iff.mpr hf), ite_eq_left hf]
      · rw [ite_eq_right (mt hinj_iff.mp hf), ite_eq_right hf]
    rw [Finset.sum_congr rfl (fun f _ ↦ hinner f), ← Finset.sum_filter, Finset.sum_const,
      nsmul_one, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_injective_linearMap_fin K hnm, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_range.mp hi).le.trans hnm
    have hpow_le : q ^ i ≤ q ^ m := Nat.pow_le_pow_right (by omega) him
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
  -- Evaluate RHS polynomial product at q ^ m
  have hrhs : (∏ i ∈ Finset.range n,
        (Polynomial.X - Polynomial.C ((q : ℤ) ^ i))).eval ((q : ℤ) ^ m) =
      ∏ i ∈ Finset.range n, ((q : ℤ) ^ m - (q : ℤ) ^ i) := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [← hD_lhs, hD_rhs, hrhs]

/-- If `A` is not a flat of `Matroid.projGeomMatroid K (Fin n → K)`, then the contraction by `A`
contains a loop. -/
theorem projGeomMatroid_contract_exists_isLoop_of_not_isFlat {K : Type*} [DivisionRing K]
    {n : ℕ} {A : Set (ℙ K (Fin n → K))}
    (hA : ¬ (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A) :
    ∃ e, ((Matroid.projGeomMatroid K (Fin n → K)) ／ A).IsLoop e := by
  let M := Matroid.projGeomMatroid K (Fin n → K)
  have hsub : A ⊆ M.closure A := M.subset_closure A (subset_univ A)
  have hnot_sub : ¬ M.closure A ⊆ A := fun hle ↦
    hA (Matroid.isFlat_iff_closure_eq.mpr (Subset.antisymm hle hsub))
  obtain ⟨e, he_cl, heA⟩ := not_subset.mp hnot_sub
  exact ⟨e, Matroid.contract_isLoop_iff_mem_closure.mpr ⟨he_cl, heA⟩⟩

/-- If `A` is not a flat of `Matroid.projGeomMatroid K (Fin n → K)`, then the characteristic
polynomial of `(Matroid.projGeomMatroid K (Fin n → K)) ／ A` vanishes. -/
theorem projGeomMatroid_contract_charPoly_of_not_isFlat {K : Type*} [DivisionRing K] [Finite K]
    {n : ℕ} {A : Set (ℙ K (Fin n → K))}
    (hA : ¬ (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A) :
    ((Matroid.projGeomMatroid K (Fin n → K)) ／ A).charPoly = 0 :=
  charPoly_eq_zero_of_exists_isLoop (projGeomMatroid_contract_exists_isLoop_of_not_isFlat hA)

private lemma simplification_charPoly_eq {α : Type*} (L : Matroid α) [L.Finite] [L.Loopless] :
    L.simplification.charPoly = L.charPoly := by
  classical
  rw [Matroid.charPoly_eq_finsum_flat L.simplification, Matroid.charPoly_eq_finsum_flat L,
    ← finsum_comp_equiv (Matroid.simplificationFlatOrderIso L).toEquiv]
  refine finsum_congr fun F ↦ ?_
  change Polynomial.C (L.simplification.flatMobius ⊥ (Matroid.simplificationFlatOrderIso L F)) *
      Polynomial.X ^ (L.simplification.rank -
        L.simplification.rk (Matroid.simplificationFlatOrderIso L F : Set α)) =
    Polynomial.C (L.flatMobius ⊥ F) * Polynomial.X ^ (L.rank - L.rk (F : Set α))
  have hmu : L.simplification.flatMobius ⊥ (Matroid.simplificationFlatOrderIso L F) =
      L.flatMobius ⊥ F := by
    let _ : DecidableEq L.Flat := Classical.decEq L.Flat
    let _ : DecidableEq L.simplification.Flat := Classical.decEq L.simplification.Flat
    rw [Matroid.flatMobius_def, Matroid.flatMobius_def,
      ← (Matroid.simplificationFlatOrderIso L).map_bot]
    exact OrderIso.mu_map (Matroid.simplificationFlatOrderIso L) ⊥ F
  rw [hmu, Matroid.simplification_rank_eq, Matroid.simplification_rk_eq]

/-- For any flat `A` of `Matroid.projGeomMatroid K (Fin n → K)` over a division ring `K`, the
simplification of the contraction `(Matroid.projGeomMatroid K (Fin n → K)) ／ A` is isomorphic to
`Matroid.projGeomMatroid K (Fin (n - rk A) → K)`. -/
theorem projGeomMatroid_contract_simplification_isIso {K : Type*} [DivisionRing K]
    {n : ℕ} {A : Set (ℙ K (Fin n → K))}
    (hA : (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A) :
    (((Matroid.projGeomMatroid K (Fin n → K)) ／ A).simplification).IsIso
      (Matroid.projGeomMatroid K
        (Fin (n - (Matroid.projGeomMatroid K (Fin n → K)).rk A) → K)) := by
  classical
  let V := Fin n → K
  let M := Matroid.projGeomMatroid K V
  let r := n - M.rk A
  let W : Submodule K V := Submodule.span K (Projectivization.rep '' A)
  have hAW : A = {x : ℙ K V | x.rep ∈ W} := by
    rw [← hA.closure, Matroid.projGeomMatroid_closure_eq]
  have hL_loopless : (M ／ A).Loopless := by
    rw [Matroid.loopless_iff_forall_not_isLoop]
    intro e _ hl
    obtain ⟨he_cl, heA⟩ := Matroid.contract_isLoop_iff_mem_closure.mp hl
    exact heA (hA.closure ▸ he_cl)
  have hdimQ : Module.finrank K (V ⧸ W) = r := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    have h2 : Module.finrank K W = M.rk A := (Matroid.projGeomMatroid_rk_eq_finrank K V A).symm
    rw [Module.finrank_fin_fun, h2] at h1
    omega
  let φ : (V ⧸ W) ≃ₗ[K] (Fin r → K) :=
    LinearEquiv.ofFinrankEq (V ⧸ W) (Fin r → K) (hdimQ.trans (Module.finrank_fin_fun K).symm)
  let w : ℙ K V → (Fin r → K) := fun x ↦ φ (Submodule.mkQ W x.rep)
  have hMA_eq : M ／ A = Matroid.vectorMatroid K w (Set.univ \ A) := by
    have hc := Matroid.vectorMatroid_contract K (fun x : ℙ K V ↦ x.rep) Set.univ A
    rw [inter_univ] at hc
    change (Matroid.vectorMatroid K (fun x : ℙ K V ↦ x.rep) Set.univ) ／ A = _
    rw [hc, ← Matroid.vectorMatroid_comp_of_injective φ.toLinearMap φ.injective]
    rfl
  let S := (M ／ A).simplificationGround
  have hSE : S ⊆ Set.univ \ A := by
    have h := (M ／ A).simplificationGround_subset
    rwa [Matroid.contract_ground, Matroid.projGeomMatroid_ground] at h
  have hS_eq : (M ／ A).simplification = Matroid.vectorMatroid K w S := by
    change (M ／ A) ↾ S = Matroid.vectorMatroid K w S
    rw [hMA_eq, Matroid.vectorMatroid_restrict K w hSE]
  have hw_ne : ∀ x ∈ S, w x ≠ 0 := fun x hx h0 ↦ by
    have hmk0 : Submodule.mkQ W x.rep = 0 := φ.injective (h0.trans φ.map_zero.symm)
    have hxW : x.rep ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hmk0
    exact (hSE hx).2 (hAW ▸ hxW)
  let p : S → ℙ K (Fin r → K) := fun x ↦ Projectivization.mk K (w x.1) (hw_ne x.1 x.2)
  have hp_inj : Injective p := fun x y hxy ↦ by
    by_contra hne
    have hxy_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hxy
    have hind : ((M ／ A).simplification).Indep {x.1, y.1} := pair_indep x.2 y.2
    rw [hS_eq, Matroid.vectorMatroid_indep_iff] at hind
    have hli : LinearIndepOn K w {x.1, y.1} := hind.2
    rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hxy_val), image_singleton] at hli
    exact hli.2 (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  have hp_surj : Surjective p := fun q ↦ by
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W (φ.symm q.rep)
    have hvW : v ∉ W := fun hmem ↦ by
      have h0 : Submodule.mkQ W v = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
      rw [hv] at h0
      exact q.rep_ne_zero (φ.symm.injective (h0.trans φ.symm.map_zero.symm))
    have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
    let x₀ : ℙ K V := Projectivization.mk K v hv0
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
    have hx₀_notA : x₀ ∉ A := by
      rw [hAW]; intro hxW
      have hv_eq : v = (c⁻¹ : Kˣ) • x₀.rep := by rw [← hc, inv_smul_smul]
      exact hvW (hv_eq ▸ W.smul_mem (c⁻¹ : Kˣ).val hxW)
    have hx₀_E : x₀ ∈ (M ／ A).E := ⟨mem_univ x₀, hx₀_notA⟩
    let F₀ : (M ／ A).Flat := Matroid.Flat.ofClosure (M ／ A) {x₀}
    have hcl_S := Matroid.closure_inter_simplificationGround (M ／ A) F₀
    have hx₀_F₀ : x₀ ∈ (F₀ : Set (ℙ K V)) :=
      (M ／ A).mem_closure_of_mem' (mem_singleton x₀) hx₀_E
    have hne_inter : ((F₀ : Set (ℙ K V)) ∩ S).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, ← Matroid.loops, (M ／ A).loopless_iff.mp hL_loopless] at hcl_S
      exact notMem_empty x₀ (hcl_S ▸ hx₀_F₀)
    obtain ⟨s, hsF₀, hsS⟩ := hne_inter
    have hs_cl : s ∈ (M ／ A).closure {x₀} := hsF₀
    have hx₀_diff : x₀ ∈ Set.univ \ A := ⟨mem_univ x₀, hx₀_notA⟩
    rw [hMA_eq, Matroid.mem_vectorMatroid_closure_iff,
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hx₀_diff),
      image_singleton, Submodule.mem_span_singleton] at hs_cl
    obtain ⟨_, d, hd⟩ := hs_cl
    have hd0 : d ≠ 0 := fun h0 ↦ hw_ne s hsS (by rw [← hd, h0, zero_smul])
    let du : Kˣ := Units.mk0 d hd0
    have hwx₀ : w x₀ = c • q.rep := by
      change φ (Submodule.mkQ W x₀.rep) = c • q.rep
      rw [← hc, Units.smul_def, map_smul, map_smul, hv, φ.apply_symm_apply, ← Units.smul_def]
    have hws : (du * c) • q.rep = w s := by
      rw [mul_smul, ← hwx₀]
      exact hd
    refine ⟨⟨s, hsS⟩, ?_⟩
    have hmk : p ⟨s, hsS⟩ = Projectivization.mk K q.rep q.rep_ne_zero :=
      (Projectivization.mk_eq_mk_iff' K (w s) q.rep (hw_ne s hsS) q.rep_ne_zero).mpr ⟨du * c, hws⟩
    exact hmk.trans q.mk_rep
  let eqv := Equiv.ofBijective p ⟨hp_inj, hp_surj⟩
  let e : ((M ／ A).simplification).E ≃ (Matroid.projGeomMatroid K (Fin r → K)).E :=
    { toFun := fun x ↦ ⟨eqv x, mem_univ _⟩
      invFun := fun y ↦ eqv.symm y.1
      left_inv := fun x ↦ eqv.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eqv.apply_symm_apply y.1) }
  refine ⟨Matroid.Iso.ofForallIndep e fun I ↦ ?_⟩
  have hIS : ((↑) '' I : Set (ℙ K V)) ⊆ S := by rintro a ⟨x, _, rfl⟩; exact x.2
  have himg : ((↑) '' (e '' I) : Set (ℙ K (Fin r → K))) = p '' I := by
    ext q; constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x, hxI, rfl⟩
    · rintro ⟨x, hxI, rfl⟩; exact ⟨e x, ⟨x, hxI, rfl⟩, rfl⟩
  have hS_indep : ∀ J : Set (ℙ K V),
      ((M ／ A).simplification).Indep J ↔ (Matroid.vectorMatroid K w S).Indep J :=
    fun J ↦ by rw [hS_eq]
  rw [hS_indep, Matroid.vectorMatroid_indep_iff, and_iff_right hIS, himg,
    Matroid.projGeomMatroid_indep_iff]
  let e₁ : I ≃ ↑((↑) '' I : Set (ℙ K V)) := Equiv.Set.image Subtype.val I Subtype.val_injective
  let e₂ : I ≃ ↑(p '' I) := Equiv.Set.image p I hp_inj
  rw [← linearIndependent_equiv e₁, ← linearIndependent_equiv e₂]
  have hc_fun : ∀ x : I, ∃ c : Kˣ, c • w x.1.1 = (p x.1).rep := fun x ↦
    Projectivization.exists_smul_eq_mk_rep K (w x.1.1) (hw_ne x.1.1 x.1.2)
  choose c hc using hc_fun
  have h1 : ((fun x : ↑((↑) '' I : Set (ℙ K V)) ↦ w x.1) ∘ e₁) = fun x : I ↦ w x.1.1 := rfl
  have h2 : ((fun q : ↑(p '' I) ↦ q.1.rep) ∘ e₂) = fun x : I ↦ c x • w x.1.1 :=
    funext fun x ↦ (hc x).symm
  rw [h1, h2]
  exact ⟨fun h ↦ h.units_smul c, fun h ↦ by
    have h' := h.units_smul (fun x ↦ (c x)⁻¹)
    rw [show ((fun x : I ↦ (c x)⁻¹) • fun x : I ↦ c x • w x.1.1) = fun x : I ↦ w x.1.1 from
      funext fun x ↦ inv_smul_smul (c x) (w x.1.1)] at h'
    exact h'⟩

/-- For any flat `A` of `Matroid.projGeomMatroid K (Fin n → K)` over a finite field `K`, the
characteristic polynomial of the contraction `(Matroid.projGeomMatroid K (Fin n → K)) ／ A` equals
$\prod_{i = 0}^{n - r(A) - 1} (X - |K|^i)$. -/
theorem projGeomMatroid_contract_charPoly_of_isFlat {K : Type*} [Field K] [Fintype K]
    {n : ℕ} {A : Set (ℙ K (Fin n → K))}
    (hA : (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A) :
    ((Matroid.projGeomMatroid K (Fin n → K)) ／ A).charPoly =
      ∏ i ∈ Finset.range (n - (Matroid.projGeomMatroid K (Fin n → K)).rk A),
        (Polynomial.X - Polynomial.C ((Fintype.card K : ℤ) ^ i)) := by
  let M := Matroid.projGeomMatroid K (Fin n → K)
  have hL_loopless : (M ／ A).Loopless := by
    rw [Matroid.loopless_iff_forall_not_isLoop]
    intro e _ hl
    obtain ⟨he_cl, heA⟩ := Matroid.contract_isLoop_iff_mem_closure.mp hl
    exact heA (hA.closure ▸ he_cl)
  obtain ⟨iso⟩ := projGeomMatroid_contract_simplification_isIso hA
  rw [← simplification_charPoly_eq (M ／ A), iso.charPoly_eq, projGeomMatroid_charPoly]

/-- Contracting any singleton point `{p}` in the Fano matroid $PG(2, 2)$ yields a $6$-element
matroid of three $2$-element parallel classes, which is not isomorphic to the $3$-element
projective line $PG(1, 2)$. -/
theorem not_isIso_projGeomMatroid_fano_contract_singleton
    (p : ℙ (ZMod 2) (Fin 3 → ZMod 2)) :
    ¬ ((Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)) ／ {p}).IsIso
        (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)) := by
  rintro ⟨iso⟩
  have hcard_eq : ((Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)) ／ {p}).E.ncard =
      (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).E.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr iso.toEquiv
  have h3 : (Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).E.ncard = 7 := by
    rw [projGeomMatroid_ncard_ground_eq_div, ZMod.card 2]
    norm_num
  have h2 : (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).E.ncard = 3 := by
    rw [projGeomMatroid_ncard_ground_eq_div, ZMod.card 2]
    norm_num
  have hcon : ((Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)) ／ {p}).E.ncard = 6 := by
    have hpE : p ∈ (Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).E := mem_univ p
    have hs := ncard_sdiff_singleton_add_one hpE
      (Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).ground_finite
    rw [Matroid.contract_ground]
    omega
  omega

/-- Concrete rank-`1` flat witness in $PG(2, 2)$ whose unsimplified contraction is not isomorphic
to $PG(1, 2)$. -/
theorem exists_fano_singleton_isFlat_not_contract_isIso :
    ∃ p : ℙ (ZMod 2) (Fin 3 → ZMod 2),
      (Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).IsFlat {p} ∧
        (Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)).rk {p} = 1 ∧
        ¬ ((Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)) ／ {p}).IsIso
            (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)) := by
  let M := Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)
  let v0 : Fin 3 → ZMod 2 := fun _ ↦ 1
  have hv0 : v0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  let p : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) v0 hv0
  have hflat : M.IsFlat {p} :=
    (Matroid.simple_iff_isFlat_empty_and_singleton.mp (inferInstance : M.Simple)).2 p (mem_univ p)
  have hrk : M.rk {p} = 1 := by
    rw [(M.isNonloop_of_loopless (mem_univ p)).indep.rk_eq_ncard, ncard_singleton]
  exact ⟨p, hflat, hrk, not_isIso_projGeomMatroid_fano_contract_singleton p⟩

end CharPolyAndContractions

/-! ### 4. Dual Characteristic Polynomial of $PG(n - 1, q)$ -/

section DualCharPoly

private lemma finsum_powerset_projGeomMatroid_of_not_isFlat_zero
    {R : Type*} [AddCommMonoid R] (K : Type*) [Field K] [Fintype K] (n : ℕ)
    (f : ℕ → R) (g : Set (ℙ K (Fin n → K)) → R)
    (hzero : ∀ A, ¬ (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A → g A = 0)
    (hflat : ∀ A, (Matroid.projGeomMatroid K (Fin n → K)).IsFlat A →
      g A = f ((Matroid.projGeomMatroid K (Fin n → K)).rk A)) :
    (∑ᶠ A ∈ 𝒫 (Matroid.projGeomMatroid K (Fin n → K)).E, g A) =
      ∑ k ∈ Finset.range (n + 1), qBinom (Fintype.card K) n k • f k := by
  classical
  let M := Matroid.projGeomMatroid K (Fin n → K)
  have hsub : {A : Set (ℙ K (Fin n → K)) | M.IsFlat A} ⊆ 𝒫 M.E :=
    fun A hA ↦ hA.subset_ground
  have hfinP : (𝒫 M.E).Finite := M.ground_finite.powerset
  have hfinF : {A : Set (ℙ K (Fin n → K)) | M.IsFlat A}.Finite := hfinP.subset hsub
  have hzero_sdiff : (∑ᶠ A ∈ 𝒫 M.E \ {A | M.IsFlat A}, g A) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun A hA ↦ hzero A hA.2
  rw [← finsum_mem_add_sdiff hsub hfinP, hzero_sdiff, add_zero,
    finsum_mem_eq_finite_toFinset_sum _ hfinF]
  have hmaps : ∀ A ∈ hfinF.toFinset, M.rk A ∈ Finset.range (n + 1) := fun A _ ↦ by
    rw [Finset.mem_range]
    have hle := M.rk_le_rank A
    rw [projGeomMatroid_fin_fun_rank] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ A ∈ hfinF.toFinset.filter (fun A ↦ M.rk A = k), g A = f k := fun A hA ↦ by
    obtain ⟨hAF, hrk⟩ := Finset.mem_filter.mp hA
    rw [hflat A (hfinF.mem_toFinset.mp hAF), hrk]
  have hcard : (hfinF.toFinset.filter (fun A ↦ M.rk A = k)).card =
      qBinom (Fintype.card K) n k := by
    have hfinK : {A : Set (ℙ K (Fin n → K)) | M.IsFlat A ∧ M.rk A = k}.Finite :=
      hfinF.subset fun _ h ↦ h.1
    have hset : hfinF.toFinset.filter (fun A ↦ M.rk A = k) = hfinK.toFinset := by
      ext A
      simp only [Finset.mem_filter, Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hset, ← ncard_eq_toFinset_card _ hfinK]
    exact ncard_isFlat_rk_projGeomMatroid K n k
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard]

/-- Polynomial identity for the dual characteristic polynomial of $PG(n - 1, q)$ in $\mathbb{Z}[X]$:
$$X^n \chi_{PG(n - 1, q)^*}(X) = (-1)^{\frac{q^n - 1}{q - 1}} \sum_{k = 0}^n \binom{n}{k}_q
  (1 - X)^{\frac{q^k - 1}{q - 1}} \prod_{i = 0}^{n - k - 1} (X - q^i).$$ -/
theorem projGeomMatroid_dual_charPoly_mul_X_pow (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Polynomial.X ^ n * (Matroid.projGeomMatroid K (Fin n → K))✶.charPoly =
      (-1 : Polynomial ℤ) ^ ((Fintype.card K ^ n - 1) / (Fintype.card K - 1)) *
        ∑ k ∈ Finset.range (n + 1),
          (qBinom (Fintype.card K) n k : Polynomial ℤ) *
            (1 - Polynomial.X) ^ ((Fintype.card K ^ k - 1) / (Fintype.card K - 1)) *
            ∏ i ∈ Finset.range (n - k),
              (Polynomial.X - Polynomial.C ((Fintype.card K : ℤ) ^ i)) := by
  let M := Matroid.projGeomMatroid K (Fin n → K)
  have hmain := charPoly_dual_mul_X_pow (M := M)
  rw [projGeomMatroid_fin_fun_rank, projGeomMatroid_ncard_ground_eq_div] at hmain
  rw [hmain]
  congr 1
  rw [finsum_powerset_projGeomMatroid_of_not_isFlat_zero K n
    (fun k ↦ (1 - Polynomial.X) ^ ((Fintype.card K ^ k - 1) / (Fintype.card K - 1)) *
      ∏ i ∈ Finset.range (n - k), (Polynomial.X - Polynomial.C ((Fintype.card K : ℤ) ^ i)))
    (fun A ↦ (1 - Polynomial.X) ^ A.ncard * (M ／ A).charPoly)
    (fun A hA ↦ by rw [projGeomMatroid_contract_charPoly_of_not_isFlat hA, mul_zero])
    (fun A hA ↦ by rw [projGeomMatroid_ncard_of_isFlat hA,
      projGeomMatroid_contract_charPoly_of_isFlat hA])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul, natCast_qBinom, mul_assoc]

/-- Field-evaluation division formula for the dual characteristic polynomial of $PG(n - 1, q)$ over
any field `F` at any nonzero `x : F`:
$$\chi_{PG(n - 1, q)^*}(x) = \frac{(-1)^{\frac{q^n - 1}{q - 1}}}{x^n} \sum_{k = 0}^n \binom{n}{k}_q
  (1 - x)^{\frac{q^k - 1}{q - 1}} \prod_{i = 0}^{n - k - 1} (x - q^i).$$ -/
theorem projGeomMatroid_dual_charPoly_eval (K : Type*) [Field K] [Fintype K] (n : ℕ)
    {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    (Matroid.projGeomMatroid K (Fin n → K))✶.charPoly.eval₂ (algebraMap ℤ F) x =
      (-1 : F) ^ ((Fintype.card K ^ n - 1) / (Fintype.card K - 1)) / x ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (qBinom (Fintype.card K) n k : F) *
            (1 - x) ^ ((Fintype.card K ^ k - 1) / (Fintype.card K - 1)) *
            ∏ i ∈ Finset.range (n - k), (x - (Fintype.card K : F) ^ i) := by
  let ev : Polynomial ℤ →+* F := Polynomial.eval₂RingHom (algebraMap ℤ F) x
  have hpoly := congr_arg ev (projGeomMatroid_dual_charPoly_mul_X_pow K n)
  simp only [ev, map_mul, map_pow, map_neg, map_one, map_sum, map_sub, map_prod,
    RingHom.map_qBinom, map_natCast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hpoly
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  rw [div_mul_eq_mul_div, eq_div_iff hxn, mul_comm]
  exact hpoly

end DualCharPoly

/-! ### 5. Mphako's Tutte Polynomial Formula for $PG(n - 1, q)$ -/

section MphakoTuttePoly

/-- Polynomial form of Mphako's Tutte polynomial formula for $PG(n - 1, q)$ in
$\mathbb{Z}[X_0, X_1]$:
$$(X_1 - 1)^n T_{PG(n - 1, q)}(X_0, X_1) = \sum_{k = 0}^n \binom{n}{k}_q X_1^{\frac{q^k - 1}{q - 1}}
  \prod_{i = 0}^{n - k - 1} ((X_0 - 1)(X_1 - 1) - q^i).$$ -/
theorem sub_one_pow_mul_projGeomMatroid_tuttePoly (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (MvPolynomial.X 1 - 1) ^ n * (Matroid.projGeomMatroid K (Fin n → K)).tuttePoly =
      ∑ k ∈ Finset.range (n + 1),
        (qBinom (Fintype.card K) n k : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ ((Fintype.card K ^ k - 1) / (Fintype.card K - 1)) *
          ∏ i ∈ Finset.range (n - k),
            ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) -
              MvPolynomial.C ((Fintype.card K : ℤ) ^ i)) := by
  let M := Matroid.projGeomMatroid K (Fin n → K)
  let z : MvPolynomial (Fin 2) ℤ := (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1)
  have hmain := sub_one_pow_mul_tuttePoly_eq_finsum_contract (M := M)
  rw [projGeomMatroid_fin_fun_rank] at hmain
  rw [hmain]
  rw [finsum_powerset_projGeomMatroid_of_not_isFlat_zero K n
    (fun k ↦ MvPolynomial.X 1 ^ ((Fintype.card K ^ k - 1) / (Fintype.card K - 1)) *
      ∏ i ∈ Finset.range (n - k), (z - MvPolynomial.C ((Fintype.card K : ℤ) ^ i)))
    (fun A ↦ MvPolynomial.X 1 ^ A.ncard * Polynomial.aeval z (M ／ A).charPoly)
    (fun A hA ↦ by rw [projGeomMatroid_contract_charPoly_of_not_isFlat hA, map_zero, mul_zero])
    (fun A hA ↦ by
      rw [projGeomMatroid_ncard_of_isFlat hA, projGeomMatroid_contract_charPoly_of_isFlat hA,
        map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul, natCast_qBinom, mul_assoc]

/-- Repaired field-evaluation division form of Mphako's Tutte polynomial formula for $PG(n - 1, q)$
with prefactor `1 / (v - 1) ^ n` over any field `F` at `v ≠ 1`:
$$T_{PG(n - 1, q)}(u, v) = \frac{1}{(v - 1)^n} \sum_{k = 0}^n \binom{n}{k}_q
  v^{\frac{q^k - 1}{q - 1}} \prod_{i = 0}^{n - k - 1} ((u - 1)(v - 1) - q^i).$$ -/
theorem aeval_projGeomMatroid_tuttePoly (K : Type*) [Field K] [Fintype K] (n : ℕ)
    {F : Type*} [Field F] {u v : F} (hv : v ≠ 1) :
    MvPolynomial.aeval ![u, v] (Matroid.projGeomMatroid K (Fin n → K)).tuttePoly =
      1 / (v - 1) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (qBinom (Fintype.card K) n k : F) *
            v ^ ((Fintype.card K ^ k - 1) / (Fintype.card K - 1)) *
            ∏ i ∈ Finset.range (n - k), ((u - 1) * (v - 1) - (Fintype.card K : F) ^ i) := by
  let ev : MvPolynomial (Fin 2) ℤ →+* F := (MvPolynomial.aeval (![u, v] : Fin 2 → F)).toRingHom
  have hpoly := congr_arg ev (sub_one_pow_mul_projGeomMatroid_tuttePoly K n)
  simp only [ev, AlgHom.toRingHom_eq_coe, map_mul, map_pow, map_sub, map_one, map_sum, map_prod,
    RingHom.map_qBinom, map_natCast, RingHom.coe_coe, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hpoly
  have hvn : (v - 1) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hv)
  rw [one_div_mul_eq_div, eq_div_iff hvn, mul_comm]
  exact hpoly

/-- Counterexample on $PG(1, 2)$ (`K = ZMod 2, n = 2`) at `(u, v) = (3, 2)` over `ℚ`: the Tutte
polynomial evaluates to `14`, whereas replacing `1 / (v - 1) ^ 2` by `1 / (u - 1) ^ 2` yields
`7 / 2 ≠ 14`. -/
theorem projGeomMatroid_tuttePoly_ne_printed_u_denom :
    MvPolynomial.aeval ![(3 : ℚ), 2]
        (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).tuttePoly = 14 ∧
      (1 / ((3 : ℚ) - 1) ^ 2 *
        ∑ k ∈ Finset.range (2 + 1),
          (qBinom (Fintype.card (ZMod 2)) 2 k : ℚ) *
            (2 : ℚ) ^ ((Fintype.card (ZMod 2) ^ k - 1) / (Fintype.card (ZMod 2) - 1)) *
            ∏ i ∈ Finset.range (2 - k),
              (((3 : ℚ) - 1) * ((2 : ℚ) - 1) - (Fintype.card (ZMod 2) : ℚ) ^ i)) = 7 / 2 ∧
      MvPolynomial.aeval ![(3 : ℚ), 2]
        (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).tuttePoly ≠
      1 / ((3 : ℚ) - 1) ^ 2 *
        ∑ k ∈ Finset.range (2 + 1),
          (qBinom (Fintype.card (ZMod 2)) 2 k : ℚ) *
            (2 : ℚ) ^ ((Fintype.card (ZMod 2) ^ k - 1) / (Fintype.card (ZMod 2) - 1)) *
            ∏ i ∈ Finset.range (2 - k),
              (((3 : ℚ) - 1) * ((2 : ℚ) - 1) - (Fintype.card (ZMod 2) : ℚ) ^ i) := by
  have hsum : (∑ k ∈ Finset.range (2 + 1),
      (qBinom (Fintype.card (ZMod 2)) 2 k : ℚ) *
        (2 : ℚ) ^ ((Fintype.card (ZMod 2) ^ k - 1) / (Fintype.card (ZMod 2) - 1)) *
        ∏ i ∈ Finset.range (2 - k),
          (((3 : ℚ) - 1) * ((2 : ℚ) - 1) - (Fintype.card (ZMod 2) : ℚ) ^ i)) = 14 := by
    simp_rw [← natCast_qBinom]
    have hq0 : qBinom 2 2 0 = 1 := by decide
    have hq1 : qBinom 2 2 1 = 3 := by decide
    have hq2 : qBinom 2 2 2 = 1 := by decide
    rw [ZMod.card 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hq0, hq1, hq2]
    simp only [Nat.sub_zero, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have htrue : MvPolynomial.aeval ![(3 : ℚ), 2]
      (Matroid.projGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).tuttePoly = 14 := by
    rw [aeval_projGeomMatroid_tuttePoly (ZMod 2) 2 (by norm_num : (2 : ℚ) ≠ 1), hsum]
    norm_num
  have hprinted : (1 / ((3 : ℚ) - 1) ^ 2 *
      ∑ k ∈ Finset.range (2 + 1),
        (qBinom (Fintype.card (ZMod 2)) 2 k : ℚ) *
          (2 : ℚ) ^ ((Fintype.card (ZMod 2) ^ k - 1) / (Fintype.card (ZMod 2) - 1)) *
          ∏ i ∈ Finset.range (2 - k),
            (((3 : ℚ) - 1) * ((2 : ℚ) - 1) - (Fintype.card (ZMod 2) : ℚ) ^ i)) = 7 / 2 := by
    rw [hsum]
    norm_num
  exact ⟨htrue, hprinted, by rw [htrue, hprinted]; norm_num⟩

end MphakoTuttePoly

/-! ### 6. Cocycles, Major Pascal Coefficients, and the Dual Fano Matroid -/

section CocyclesAndMajorCoeffs

/-- Geometric characterization of cocircuits in $PG(n - 1, q)$: a subset `C` of `ℙ K (Fin n → K)`
is a cocircuit of `Matroid.projGeomMatroid K (Fin n → K)` if and only if `C` is the complement of a
projective hyperplane `{p | p.rep ∈ W}` with `Module.finrank K W + 1 = n`. -/
theorem projGeomMatroid_isCocircuit_iff_exists_hyperplane_submodule {K : Type*} [DivisionRing K]
    {n : ℕ} {C : Set (ℙ K (Fin n → K))} :
    (Matroid.projGeomMatroid K (Fin n → K)).IsCocircuit C ↔
      ∃ W : Submodule K (Fin n → K),
        Module.finrank K W + 1 = n ∧ C = {p : ℙ K (Fin n → K) | p.rep ∉ W} := by
  set M := Matroid.projGeomMatroid K (Fin n → K)
  have hCE : C ⊆ M.E := subset_univ C
  rw [Matroid.isCocircuit_iff_compl_isHyperplane, and_iff_left hCE,
    Matroid.isHyperplane_iff_rk_add_one_eq_rank, projGeomMatroid_fin_fun_rank]
  constructor
  · rintro ⟨hFlat, hrk⟩
    let W := projGeomMatroidFlatOrderIso K (Fin n → K) ⟨M.E \ C, hFlat⟩
    refine ⟨W, ?_, ?_⟩
    · rw [finrank_projGeomMatroidFlatOrderIso]
      exact hrk
    · have hcompl : M.E \ C = {p : ℙ K (Fin n → K) | p.rep ∈ W} := by
        change (((⟨M.E \ C, hFlat⟩ : M.Flat) : Set (ℙ K (Fin n → K))) = _)
        rw [← (projGeomMatroidFlatOrderIso K (Fin n → K)).symm_apply_apply ⟨M.E \ C, hFlat⟩]
        rfl
      ext p
      have hp : p ∈ M.E \ C ↔ p.rep ∈ W := by rw [hcompl]; rfl
      have hpE : p ∈ M.E := mem_univ p
      simp only [mem_sdiff, hpE, true_and] at hp
      simp [Set.mem_ofPred_eq, ← hp]
  · rintro ⟨W, hdim, rfl⟩
    have hcompl : M.E \ {p : ℙ K (Fin n → K) | p.rep ∉ W} =
        (((projGeomMatroidFlatOrderIso K (Fin n → K)).symm W : M.Flat) :
          Set (ℙ K (Fin n → K))) := by
      ext p
      have hpE : p ∈ M.E := mem_univ p
      simp [hpE]
    rw [hcompl, projGeomMatroid_rk_symm_eq_finrank]
    exact ⟨((projGeomMatroidFlatOrderIso K (Fin n → K)).symm W).isFlat, hdim⟩

/-- Every cocircuit of $PG(n - 1, q)$ (`Matroid.projGeomMatroid K (Fin n → K)`) has exact
cardinality `Fintype.card K ^ (n - 1)`. -/
theorem projGeomMatroid_isCocircuit_ncard (K : Type*) [Field K] [Fintype K]
    {n : ℕ} {C : Set (ℙ K (Fin n → K))}
    (hC : (Matroid.projGeomMatroid K (Fin n → K)).IsCocircuit C) :
    C.ncard = Fintype.card K ^ (n - 1) := by
  set M := Matroid.projGeomMatroid K (Fin n → K)
  set q := Fintype.card K
  obtain ⟨hH, hCE⟩ := Matroid.isCocircuit_iff_compl_isHyperplane.mp hC
  obtain ⟨hFlatH, hrkH⟩ := Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH
  rw [projGeomMatroid_fin_fun_rank] at hrkH
  have hn1 : n = (n - 1) + 1 := by omega
  have hrkH' : M.rk (M.E \ C) = n - 1 := by omega
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcardH : (M.E \ C).ncard = qBinom q (n - 1) 1 := by
    rw [projGeomMatroid_ncard_of_isFlat hFlatH, hrkH', qBinom_one_eq_pow_sub_one_div hq]
  have hcardE : M.E.ncard = qBinom q n 1 := projGeomMatroid_ncard_ground_eq_qBinom K n
  have hpart : C.ncard + (M.E \ C).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite C hCE) M.ground_finite.sdiff,
      union_sdiff_cancel hCE]
  have hstep : qBinom q n 1 = q ^ (n - 1) + qBinom q (n - 1) 1 := by
    conv_lhs => rw [hn1]
    simpa using qBinom_succ_succ_dual q (n - 1) 0
  omega

/-- Signed Pascal-triangle formula for the `Fintype.card K ^ (n - 1) - 1` leading coefficients of
the dual characteristic polynomial of $PG(n - 1, q)$: for `N = (q ^ n - 1) / (q - 1)` and any
`j < q ^ (n - 1) - 1`, the `(N - n - j)`-th coefficient equals `(-1) ^ j * N.choose j`. -/
theorem projGeomMatroid_dual_charPoly_major_coeff (K : Type*) [Field K] [Fintype K]
    {n j : ℕ} (hj : j < Fintype.card K ^ (n - 1) - 1) :
    let N := (Fintype.card K ^ n - 1) / (Fintype.card K - 1)
    ((Matroid.projGeomMatroid K (Fin n → K))✶).charPoly.coeff (N - n - j) =
      (-1 : ℤ) ^ j * (N.choose j : ℤ) := by
  intro N
  set M := Matroid.projGeomMatroid K (Fin n → K)
  have hN_eq : M.E.ncard = N := projGeomMatroid_ncard_ground_eq_div K n
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hn1 : 1 ≤ n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hj
  have hn_eq : n = (n - 1) + 1 := by omega
  have hN_sum : N = ∑ i ∈ Finset.range n, q ^ i := by
    rw [← hN_eq, projGeomMatroid_ncard_ground_eq_qBinom, qBinom_one_right]
  have hN_ge : (n - 1) + q ^ (n - 1) ≤ N := by
    rw [hN_sum]
    conv_rhs => rw [hn_eq, Finset.sum_range_succ]
    have hlow : n - 1 ≤ ∑ i ∈ Finset.range (n - 1), q ^ i := by
      calc n - 1 = ∑ _ ∈ Finset.range (n - 1), 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (n - 1), q ^ i :=
          Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q (by omega)
    omega
  have hdual_rk : M✶.rank = N - n := by
    have hr := M.rank_add_dual_rank
    rw [projGeomMatroid_fin_fun_rank, hN_eq] at hr
    omega
  have hcocirc : ∀ C, M.IsCocircuit C → q ^ (n - 1) ≤ C.ncard := fun C hC ↦
    (projGeomMatroid_isCocircuit_ncard K hC).symm.le
  have hkt : j + 2 ≤ q ^ (n - 1) := by omega
  have hkr : j ≤ M✶.rank := by omega
  have hc := charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge (M := M) hcocirc hkt hkr
  rw [hdual_rk, hN_eq] at hc
  calc M✶.charPoly.coeff (N - n - j)
      = (-1 : ℤ) ^ j * ((-1 : ℤ) ^ j * M✶.charPoly.coeff (N - n - j)) := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ℤ) ^ j * (N.choose j : ℤ) := by rw [hc]

/-- Explicit dual characteristic polynomial of the Fano matroid $F_7 = PG(2, 2)$:
$\chi_{F_7^*}(X) = X^4 - 7 X^3 + 21 X^2 - 28 X + 13$. -/
theorem fano_dual_charPoly :
    (Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2))✶.charPoly =
      Polynomial.X ^ 4 - 7 * Polynomial.X ^ 3 + 21 * Polynomial.X ^ 2 -
        28 * Polynomial.X + 13 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℤ) ≠ 0))
  rw [projGeomMatroid_dual_charPoly_mul_X_pow (ZMod 2) 3]
  simp_rw [← natCast_qBinom]
  have hq0 : qBinom 2 3 0 = 1 := by decide
  have hq1 : qBinom 2 3 1 = 7 := by decide
  have hq2 : qBinom 2 3 2 = 7 := by decide
  have hq3 : qBinom 2 3 3 = 1 := by decide
  rw [ZMod.card 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hq0, hq1, hq2, hq3]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero,
    pow_one, Int.reducePow, map_one, map_ofNat]
  ring

/-- The degree-`2` coefficient of the dual Fano characteristic polynomial $\chi_{F_7^*}$ equals
`21 = Nat.choose 7 2`. -/
theorem fano_dual_charPoly_coeff_two :
    ((Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2))✶).charPoly.coeff 2 = 21 := by
  rw [fano_dual_charPoly]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Counterexample on $F_7 = PG(2, 2)$ (`N = 7, N' = 4, k = 3, N' - k + 1 = 2`) showing that the
`X ^ 2` coefficient of $\chi_{F_7^*}$ (`21`) does not equal `(-1) ^ 2 * Nat.choose 7 3` (`35`). -/
theorem fano_dual_charPoly_coeff_two_ne_choose_three :
    ((Matroid.projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2))✶).charPoly.coeff 2 ≠
      (-1 : ℤ) ^ 2 * ((7 : ℕ).choose 3 : ℤ) := by
  rw [fano_dual_charPoly_coeff_two]
  decide

end CocyclesAndMajorCoeffs

end Papers.arxiv_2404_09347
