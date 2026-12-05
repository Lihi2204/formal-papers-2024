module

/- Source paper attribution (adapted work):
   Adapted from: Masood Aryapoor, "A new notion of semiprime submodules",
   arXiv:2412.08153 (v1), https://arxiv.org/abs/2412.08153v1 (DOI:
   10.1142/s0219498826502026). Copyright (c) 2024 Masood Aryapoor, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Int.Basic

/-!
# Colon-Semiprime Submodules and Their Elementary Properties (`arXiv:2412.08153`, Section 2.1)

Lean 4 formalization under standard Lean axioms of Definition 2.1 and Section 2.1 of Masood
Aryapoor, *A new notion of semiprime submodules*
(`SemiPrimeSubmodules.tex`, `arXiv:2412.08153v1`).

For a module $M$ over a commutative ring $R$, Aryapoor defines a submodule $N \le M$ to be
semiprime if $m \in (N : m) M$ implies $m \in N$ for every $m \in M$, where
$(N : m) = \{r \in R \mid r m \in N\}$ is represented canonically by `N.colon {m}` and $(N : m) M$
by `(N.colon {m}) • (⊤ : Submodule R M)`. Because `Submodule.IsSemiprime` in
`PaperLib.RingTheory.Submodule.Prime` already denotes Dauns' classical proper square-scalar
notion ($N \neq \top$ and $r^2 m \in N \implies r m \in N$, cited in the Introduction of
`SemiPrimeSubmodules.tex`), Aryapoor's colon-module condition is named `Submodule.IsColonSemiprime`
in `namespace Submodule`.

## Main declarations

- `Submodule.IsColonSemiprime`, `Submodule.isColonSemiprime_def`,
  `Submodule.isColonSemiprime_iff`: Aryapoor's colon-semiprime predicate
  $m \in (N : m) M \implies m \in N$.
- `Submodule.isColonSemiprime_pi_iff`, `Submodule.isColonSemiprime_fin_pi_iff`,
  `Submodule.isColonSemiprime_ideal_iff`: coordinate characterization on finite free modules $R^n$
  and equivalence with radical ideals (`Ideal.IsRadical`) for $n = 1$ (Proposition 2.1).
- `Submodule.isColonSemiprime_sInf`, `Submodule.isColonSemiprime_iInf`,
  `Submodule.IsColonSemiprime.inf`, `Submodule.isColonSemiprime_top`: closure of colon-semiprime
  submodules under arbitrary intersections.
- `Submodule.IsPrime.isColonSemiprime`: every prime submodule (`Submodule.IsPrime`) is
  colon-semiprime.
- `Submodule.IsColonSemiprime.smul_mem_of_sq_smul_mem`,
  `Submodule.IsColonSemiprime.isRadical_colon_singleton`,
  `Submodule.IsColonSemiprime.isSemiprime`: every colon-semiprime submodule satisfies
  $r^2 m \in N \implies r m \in N$, equivalently $(N : m)$ is a radical ideal for every $m \in M$,
  and when proper is Dauns-semiprime.
- `Submodule.isColonSemiprime_comap_iff_of_surjective`, `Submodule.isColonSemiprime_comap_mkQ_iff`,
  `Submodule.isColonSemiprime_map_mkQ_iff`, `Submodule.colonSemiprimeQuotientOrderIso`: quotient
  correspondence between colon-semiprime submodules of $M$ containing $M'$ and colon-semiprime
  submodules of $M / M'$.
- `Submodule.daunsNotColonWitness`, `Submodule.isSemiprime_daunsNotColonWitness`,
  `Submodule.not_isColonSemiprime_daunsNotColonWitness`: explicit rank-2 free $\mathbb{Z}[X]$-module
  witness strictly separating Dauns' `Submodule.IsSemiprime` from `Submodule.IsColonSemiprime`.

## Source correspondence

- `SemiPrimeSubmodules.tex` (`arXiv:2412.08153v1`):
  - Section 2, Definition 2.1 (`\label{def: semiprime}`, lines 75--79):
    `Submodule.IsColonSemiprime`, `Submodule.isColonSemiprime_def`,
    `Submodule.isColonSemiprime_iff`.
  - Section 2.1, Proposition 2.1 (unlabelled, lines 87--94):
    `Submodule.isColonSemiprime_pi_iff`, `Submodule.isColonSemiprime_fin_pi_iff`,
    `Submodule.isColonSemiprime_ideal_iff`.
  - Section 2.1, Proposition 2.2 (`\label{prop:intersection of semiprime}`, lines 96--101):
    `Submodule.isColonSemiprime_sInf`, `Submodule.isColonSemiprime_iInf`,
    `Submodule.IsColonSemiprime.inf`, `Submodule.isColonSemiprime_top`.
  - Section 2.1, Proposition 2.3 (`\label{prop:prime implies semiprime}`, lines 103--108):
    `Submodule.IsPrime.isColonSemiprime`.
  - Section 2.1, Proposition 2.4 (`\label{prop:(N:M) is radical}`, lines 110--116):
    `Submodule.IsColonSemiprime.smul_mem_of_sq_smul_mem`,
    `Submodule.IsColonSemiprime.isRadical_colon_singleton`,
    `Submodule.IsColonSemiprime.isSemiprime`.
  - Section 2.1, Proposition 2.5 (`\label{prop:correspondence}`, lines 118--125):
    `Submodule.isColonSemiprime_comap_iff_of_surjective`,
    `Submodule.isColonSemiprime_comap_mkQ_iff`, `Submodule.isColonSemiprime_map_mkQ_iff`,
    `Submodule.colonSemiprimeQuotientOrderIso`.

## Formalization Notes

None in Section 2.1 (see `README.md#formalization-notes` for the Section 2.2 remark note).
-/

@[expose] public section

namespace Submodule

/-! ### Definition of colon-semiprime submodules and free-module / ideal characterizations -/

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A submodule $N$ of an $R$-module $M$ is *colon-semiprime* (semiprime in the sense of Aryapoor)
if $m \in (N :_R m) M$ implies $m \in N$ for every $m \in M$. -/
protected def IsColonSemiprime (N : Submodule R M) : Prop :=
  ∀ ⦃m : M⦄, m ∈ (N.colon {m}) • (⊤ : Submodule R M) → m ∈ N

/-- Definitional unfolding of `Submodule.IsColonSemiprime`. -/
theorem isColonSemiprime_def {N : Submodule R M} :
    N.IsColonSemiprime = ∀ ⦃m : M⦄, m ∈ (N.colon {m}) • (⊤ : Submodule R M) → m ∈ N :=
  rfl

/-- Characterization of `Submodule.IsColonSemiprime` in terms of element-colon module products. -/
theorem isColonSemiprime_iff {N : Submodule R M} :
    N.IsColonSemiprime ↔ ∀ ⦃m : M⦄, m ∈ (N.colon {m}) • (⊤ : Submodule R M) → m ∈ N :=
  Iff.rfl

/-- Elimination principle for `Submodule.IsColonSemiprime`: if $m \in (N :_R m) M$, then
$m \in N$. -/
theorem IsColonSemiprime.mem_of_mem_colon_smul_top {N : Submodule R M}
    (hN : N.IsColonSemiprime) {m : M} (hm : m ∈ (N.colon {m}) • (⊤ : Submodule R M)) :
    m ∈ N :=
  hN hm

/-- The improper submodule $\top \le M$ is always colon-semiprime. -/
@[simp]
theorem isColonSemiprime_top : (⊤ : Submodule R M).IsColonSemiprime :=
  fun _ _ ↦ mem_top

/-- A submodule $N$ of a finite free module $\iota \to R$ is colon-semiprime if and only if for
every $m : \iota \to R$, having $m_i \cdot m \in N$ for all $i : \iota$ implies $m \in N$. -/
theorem isColonSemiprime_pi_iff {ι : Type*} [Finite ι] {N : Submodule R (ι → R)} :
    N.IsColonSemiprime ↔ ∀ m : ι → R, (∀ i : ι, m i • m ∈ N) → m ∈ N := by
  refine ⟨fun hN m hm ↦ hN ?_, fun h m hm ↦ h m fun i ↦ ?_⟩
  · classical
    cases nonempty_fintype ι
    have hsum :
        (∑ i : ι, m i • Pi.single i (1 : R)) ∈ (N.colon {m}) • (⊤ : Submodule R (ι → R)) :=
      sum_mem fun i _ ↦ Submodule.smul_mem_smul (mem_colon_singleton.mpr (hm i)) mem_top
    have heq : (∑ i : ι, m i • Pi.single i (1 : R)) = m := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rwa [heq] at hsum
  · have hcoord : ∀ y ∈ (N.colon {m}) • (⊤ : Submodule R (ι → R)), y i ∈ N.colon {m} := by
      intro y hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr z _
        rw [Pi.smul_apply, smul_eq_mul, mul_comm]
        exact (N.colon {m}).mul_mem_left (z i) hr
      · intro x z hx hz
        exact (N.colon {m}).add_mem hx hz
    exact mem_colon_singleton.mp (hcoord m hm)

/-- Specialization of `Submodule.isColonSemiprime_pi_iff` to the standard free module
$\mathrm{Fin}\,n \to R = R^n$. -/
theorem isColonSemiprime_fin_pi_iff {n : ℕ} {N : Submodule R (Fin n → R)} :
    N.IsColonSemiprime ↔ ∀ m : Fin n → R, (∀ i : Fin n, m i • m ∈ N) → m ∈ N :=
  isColonSemiprime_pi_iff

/-- An ideal $I$ of a commutative semiring $R$, viewed as an $R$-submodule of $R$, is
colon-semiprime if and only if $I$ is a radical (semiprime) ideal of $R$. -/
@[simp, grind =]
theorem isColonSemiprime_ideal_iff {I : Ideal R} :
    Submodule.IsColonSemiprime (I : Submodule R R) ↔ I.IsRadical := by
  refine ⟨fun hI ↦ ?_, fun hrad m hm ↦ ?_⟩
  · rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
    intro r hr
    apply hI
    have hmem : r ∈ (I : Submodule R R).colon {r} := by
      rw [mem_colon_singleton, smul_eq_mul, ← sq]
      exact hr
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem_smul hmem (mem_top : (1 : R) ∈ ⊤)
  · have hmul : ∀ y ∈ ((I : Submodule R R).colon {m}) • (⊤ : Submodule R R), y * m ∈ I := by
      intro y hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr z _
        rw [mem_colon_singleton, smul_eq_mul] at hr
        rw [smul_eq_mul, mul_right_comm]
        exact I.mul_mem_right z hr
      · intro x z hx hz
        rw [add_mul]
        exact I.add_mem hx hz
    have hsq : m ^ 2 ∈ I := by
      rw [sq]
      exact hmul m hm
    exact hrad ⟨2, hsq⟩

/-! ### Intersections, prime submodules, and radical element-colon ideals -/

/-- The infimum `sInf S` of any set $S$ of colon-semiprime submodules of $M$ is colon-semiprime. -/
theorem isColonSemiprime_sInf {S : Set (Submodule R M)}
    (hS : ∀ N ∈ S, N.IsColonSemiprime) : (sInf S).IsColonSemiprime := by
  intro m hm
  rw [mem_sInf]
  intro N hNS
  exact hS N hNS (Submodule.smul_mono (colon_mono (sInf_le hNS) Set.Subset.rfl) le_rfl hm)

/-- The indexed intersection `⨅ i, f i` of any family of colon-semiprime submodules of $M$ is
colon-semiprime. -/
theorem isColonSemiprime_iInf {ι : Sort*} {f : ι → Submodule R M}
    (hf : ∀ i, (f i).IsColonSemiprime) : (⨅ i, f i).IsColonSemiprime :=
  isColonSemiprime_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- The binary intersection $N_1 \sqcap N_2$ of two colon-semiprime submodules is
colon-semiprime. -/
protected theorem IsColonSemiprime.inf {N₁ N₂ : Submodule R M}
    (h₁ : N₁.IsColonSemiprime) (h₂ : N₂.IsColonSemiprime) : (N₁ ⊓ N₂).IsColonSemiprime := by
  intro m hm
  exact ⟨h₁ (Submodule.smul_mono (colon_mono inf_le_left Set.Subset.rfl) le_rfl hm),
    h₂ (Submodule.smul_mono (colon_mono inf_le_right Set.Subset.rfl) le_rfl hm)⟩

/-- Every prime submodule of $M$ is colon-semiprime. -/
theorem IsPrime.isColonSemiprime {P : Submodule R M} (hP : P.IsPrime) :
    P.IsColonSemiprime := by
  intro m hm
  by_cases hle : P.colon {m} ≤ P.colon Set.univ
  · have htop : (P.colon Set.univ) • (⊤ : Submodule R M) ≤ P := by
      rw [Submodule.smul_le]
      intro r hr x _
      exact mem_colon_univ_iff.mp hr x
    exact htop (Submodule.smul_mono hle le_rfl hm)
  · rw [IsConcreteLE.not_le_iff_exists] at hle
    obtain ⟨r, hrm, hrM⟩ := hle
    exact hP.mem_of_smul_mem (mem_colon_singleton.mp hrm) hrM

/-- If $N \le M$ is colon-semiprime and $r^2 \cdot m \in N$, then $r \cdot m \in N$. -/
theorem IsColonSemiprime.smul_mem_of_sq_smul_mem {N : Submodule R M}
    (hN : N.IsColonSemiprime) {r : R} {m : M} (h : (r ^ 2) • m ∈ N) : r • m ∈ N := by
  apply hN
  have hr : r ∈ N.colon {r • m} := by
    rw [mem_colon_singleton, ← mul_smul, ← sq]
    exact h
  exact Submodule.smul_mem_smul hr (mem_top : m ∈ ⊤)

/-- If $N \le M$ is colon-semiprime, then the element-colon ideal $(N :_R m)$ is a radical
(semiprime) ideal of $R$ for every $m \in M$. -/
theorem IsColonSemiprime.isRadical_colon_singleton {N : Submodule R M}
    (hN : N.IsColonSemiprime) (m : M) : (N.colon {m}).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro r hr
  rw [mem_colon_singleton] at hr ⊢
  exact hN.smul_mem_of_sq_smul_mem hr

/-- Every proper colon-semiprime submodule is semiprime in Dauns' sense
(`Submodule.IsSemiprime`). -/
theorem IsColonSemiprime.isSemiprime {N : Submodule R M}
    (hN : N.IsColonSemiprime) (hne : N ≠ ⊤) : N.IsSemiprime :=
  ⟨hne, fun {_ _} hsq ↦ hN.smul_mem_of_sq_smul_mem hsq⟩

/-- Pulling back a colon-semiprime submodule along scalar multiplication by $r \in R$ yields a
colon-semiprime submodule. -/
theorem IsColonSemiprime.comap_lsmul {N : Submodule R M}
    (hN : N.IsColonSemiprime) (r : R) :
    (N.comap (LinearMap.lsmul R M r)).IsColonSemiprime := by
  intro z hz
  have hcol : (N.comap (LinearMap.lsmul R M r)).colon {z} = N.colon {r • z} := by
    ext s
    simp only [mem_colon_singleton, mem_comap, LinearMap.lsmul_apply, smul_comm s r z]
  rw [hcol] at hz
  exact hN (Submodule.smul_mem _ r hz)

/-! ### Homomorphism and quotient correspondence -/

/-- Pulling back a submodule along a surjective $R$-linear map preserves and reflects
`Submodule.IsColonSemiprime`. -/
theorem isColonSemiprime_comap_iff_of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {P : Submodule R M'} :
    (P.comap f).IsColonSemiprime ↔ P.IsColonSemiprime := by
  refine ⟨fun hcom q hq ↦ ?_, fun hP m hm ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hf q
    have hcol : P.colon {f m} = (P.comap f).colon {m} := by
      ext r
      simp only [mem_colon_singleton, mem_comap, map_smul]
    rw [hcol] at hq
    have hsurj : (⊤ : Submodule R M') = (⊤ : Submodule R M).map f := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    have hmap : ((P.comap f).colon {m}) • (⊤ : Submodule R M') =
        (((P.comap f).colon {m}) • (⊤ : Submodule R M)).map f := by
      rw [hsurj, Submodule.map_smul'']
    rw [hmap] at hq
    obtain ⟨y, hy, hy_eq⟩ := mem_map.mp hq
    have hcol_y : (P.comap f).colon {m} = (P.comap f).colon {y} := by
      ext r
      simp only [mem_colon_singleton, mem_comap, map_smul, hy_eq]
    rw [hcol_y] at hy
    have hyP : f y ∈ P := hcom hy
    rwa [hy_eq] at hyP
  · have hcol : (P.comap f).colon {m} = P.colon {f m} := by
      ext r
      simp only [mem_colon_singleton, mem_comap, map_smul]
    have hfm : f m ∈ (P.colon {f m}) • (⊤ : Submodule R M') := by
      rw [← hcol]
      have hmap : f m ∈ (((P.comap f).colon {m}) • (⊤ : Submodule R M)).map f :=
        mem_map_of_mem hm
      rw [Submodule.map_smul''] at hmap
      exact Submodule.smul_mono le_rfl le_top hmap
    exact hP hfm

@[simp, grind =]
theorem isColonSemiprime_comap_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {P' : Submodule R M'} :
    (P'.comap e.toLinearMap).IsColonSemiprime ↔ P'.IsColonSemiprime :=
  isColonSemiprime_comap_iff_of_surjective e.surjective

@[simp, grind =]
theorem isColonSemiprime_map_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {P : Submodule R M} :
    (P.map e.toLinearMap).IsColonSemiprime ↔ P.IsColonSemiprime := by
  rw [← isColonSemiprime_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pulling back a submodule of $M / M'$ along the quotient map `M'.mkQ` preserves and reflects
`Submodule.IsColonSemiprime`. -/
@[simp, grind =]
theorem isColonSemiprime_comap_mkQ_iff {M' : Submodule R M} {P : Submodule R (M ⧸ M')} :
    (P.comap M'.mkQ).IsColonSemiprime ↔ P.IsColonSemiprime :=
  isColonSemiprime_comap_iff_of_surjective (mkQ_surjective M')

/-- For submodules $M' \le N \le M$, the quotient submodule $N / M' \le M / M'$ is colon-semiprime
if and only if $N$ is colon-semiprime in $M$. -/
theorem isColonSemiprime_map_mkQ_iff {M' N : Submodule R M} (hM'N : M' ≤ N) :
    (N.map M'.mkQ).IsColonSemiprime ↔ N.IsColonSemiprime := by
  rw [← isColonSemiprime_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hM'N]

/-- Canonical order-preserving bijection $N \mapsto N / M'$ between colon-semiprime submodules of
$M$ containing $M'$ and colon-semiprime submodules of the quotient module $M / M'$. -/
def colonSemiprimeQuotientOrderIso (M' : Submodule R M) :
    {N : Submodule R M // M' ≤ N ∧ N.IsColonSemiprime} ≃o
      {Q : Submodule R (M ⧸ M') // Q.IsColonSemiprime} where
  toFun N := ⟨N.1.map M'.mkQ, (isColonSemiprime_map_mkQ_iff N.2.1).mpr N.2.2⟩
  invFun Q := ⟨Q.1.comap M'.mkQ, le_comap_mkQ M' Q.1, isColonSemiprime_comap_mkQ_iff.mpr Q.2⟩
  left_inv N := Subtype.ext (by
    dsimp only
    rw [comap_map_mkQ, sup_eq_right.mpr N.2.1])
  right_inv Q := Subtype.ext (by
    dsimp only
    exact map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr (mkQ_surjective M')]
      exact le_top))
  map_rel_iff' := by
    intro N₁ N₂
    change N₁.1.map M'.mkQ ≤ N₂.1.map M'.mkQ ↔ N₁.1 ≤ N₂.1
    rw [map_le_iff_le_comap, comap_map_mkQ, sup_eq_right.mpr N₂.2.1]

/-- Definitional unfolding of `Submodule.colonSemiprimeQuotientOrderIso`. -/
theorem colonSemiprimeQuotientOrderIso_def (M' : Submodule R M)
    (N : {N : Submodule R M // M' ≤ N ∧ N.IsColonSemiprime}) :
    (colonSemiprimeQuotientOrderIso M' N).1 = N.1.map M'.mkQ :=
  rfl

@[simp]
theorem colonSemiprimeQuotientOrderIso_apply_coe (M' : Submodule R M)
    (N : {N : Submodule R M // M' ≤ N ∧ N.IsColonSemiprime}) :
    ((colonSemiprimeQuotientOrderIso M' N : {Q : Submodule R (M ⧸ M') // Q.IsColonSemiprime}) :
      Submodule R (M ⧸ M')) = N.1.map M'.mkQ :=
  rfl

@[simp]
theorem colonSemiprimeQuotientOrderIso_symm_apply_coe (M' : Submodule R M)
    (Q : {Q : Submodule R (M ⧸ M') // Q.IsColonSemiprime}) :
    ((colonSemiprimeQuotientOrderIso M').symm Q : Submodule R M) = Q.1.comap M'.mkQ :=
  rfl

end CommRing

/-! ### Separating witness between Dauns semiprimeness and `Submodule.IsColonSemiprime` -/

section SeparatingWitness

open Polynomial

/-- The vector $(2, X) \in \mathbb{Z}[X]^2$. -/
noncomputable def vecTwoX : Fin 2 → ℤ[X]
  | 0 => 2
  | 1 => X

/-- Definitional unfolding of `Submodule.vecTwoX`. -/
theorem vecTwoX_def (i : Fin 2) :
    vecTwoX i = match i with | 0 => 2 | 1 => X := by
  rcases i with ⟨_ | _ | _, hi⟩
  · rfl
  · rfl
  · omega

@[simp]
theorem vecTwoX_zero : vecTwoX 0 = 2 :=
  rfl

@[simp]
theorem vecTwoX_one : vecTwoX 1 = X :=
  rfl

/-- The $\mathbb{Z}[X]$-submodule $(2, X) \cdot \mathbb{Z}[X] (2, X) \le \mathbb{Z}[X]^2$, which is
semiprime in Dauns' classical sense (`Submodule.IsSemiprime`) yet fails Aryapoor's
`Submodule.IsColonSemiprime` because $(2, X) \notin N$ while $2 (2, X) \in N$ and
$X (2, X) \in N$. -/
noncomputable def daunsNotColonWitness : Submodule ℤ[X] (Fin 2 → ℤ[X]) :=
  Ideal.span {(2 : ℤ[X]), X} • span ℤ[X] {vecTwoX}

/-- Definitional unfolding of `Submodule.daunsNotColonWitness`. -/
theorem daunsNotColonWitness_def :
    daunsNotColonWitness = Ideal.span {(2 : ℤ[X]), X} • span ℤ[X] {vecTwoX} :=
  rfl

private lemma mem_daunsNotColonWitness_iff {v : Fin 2 → ℤ[X]} :
    v ∈ daunsNotColonWitness ↔
      ∃ h ∈ Ideal.span {(2 : ℤ[X]), X}, v = h • vecTwoX := by
  refine ⟨fun hv ↦ ?_,
    fun ⟨h, hh, hveq⟩ ↦ hveq ▸ Submodule.smul_mem_smul hh (mem_span_singleton_self _)⟩
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro r hr w hw
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hw
    exact ⟨r * c, Ideal.mul_mem_right c _ hr, (mul_smul r c _).symm⟩
  · rintro v₁ v₂ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem hh₁ hh₂, (add_smul h₁ h₂ _).symm⟩

private lemma eval_zero_even_of_mem_span_two_X {h : ℤ[X]}
    (hh : h ∈ Ideal.span {(2 : ℤ[X]), X}) : 2 ∣ h.eval 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · simp
    · rw [Set.mem_singleton_iff.mp hp, eval_X]
      exact dvd_zero 2
  · simp
  · intro p q _ _ hp hq
    rw [eval_add]
    exact dvd_add hp hq
  · intro c p _ hp
    rw [smul_eq_mul, eval_mul]
    exact dvd_mul_of_dvd_right hp (c.eval 0)

private lemma vecTwoX_notMem_daunsNotColonWitness :
    vecTwoX ∉ daunsNotColonWitness := by
  intro hmem
  obtain ⟨h, hh, heq⟩ := mem_daunsNotColonWitness_iff.mp hmem
  have h0 : (2 : ℤ) = h.eval 0 * 2 := by
    have hpol : (2 : ℤ[X]) = h * 2 := by
      have hcon := congrFun heq 0
      simpa only [vecTwoX_zero, Pi.smul_apply, smul_eq_mul] using hcon
    simpa using congrArg (eval 0) hpol
  have h1 : h.eval 0 = 1 := by omega
  have hdvd : (2 : ℤ) ∣ 1 := h1 ▸ eval_zero_even_of_mem_span_two_X hh
  omega

private lemma eq_smul_two_X_of_X_mul_eq_two_mul {a b : ℤ[X]} (hab : X * a = 2 * b) :
    ∃ c : ℤ[X], a = 2 * c ∧ b = X * c := by
  have hb0 : IsRoot b 0 := by
    change b.eval 0 = 0
    have hev := congrArg (eval 0) hab
    simp only [eval_mul, eval_X, zero_mul, eval_ofNat] at hev
    omega
  obtain ⟨c, hc⟩ := dvd_iff_isRoot.mpr hb0
  have hb : b = X * c := by simpa using hc
  refine ⟨c, ?_, hb⟩
  apply mul_left_cancel₀ (X_ne_zero : (X : ℤ[X]) ≠ 0)
  calc
    X * a = 2 * (X * c) := by rw [← hb, hab]
    _ = X * (2 * c) := by ring

private lemma mem_span_two_X_iff {p : ℤ[X]} :
    p ∈ Ideal.span {(2 : ℤ[X]), X} ↔ 2 ∣ p.eval 0 := by
  refine ⟨eval_zero_even_of_mem_span_two_X, fun ⟨k, hk⟩ ↦ ?_⟩
  have hroot : IsRoot (p - C (p.eval 0)) 0 := by
    change (p - C (p.eval 0)).eval 0 = 0
    simp
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hq' : p - C (p.eval 0) = X * q := by simpa using hq
  have hp : p = 2 * C k + X * q := by
    have hc : C (p.eval 0) = (2 : ℤ[X]) * C k := by
      rw [hk, map_mul, map_ofNat]
    calc
      p = C (p.eval 0) + (p - C (p.eval 0)) := by ring
      _ = 2 * C k + X * q := by rw [← hq', hc]
  rw [hp]
  exact add_mem
    (Ideal.mul_mem_right (C k) _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right q _ (Ideal.subset_span (by simp)))

/-- The submodule `daunsNotColonWitness` of $\mathbb{Z}[X]^2$ is semiprime in Dauns' sense
(`Submodule.IsSemiprime`). -/
theorem isSemiprime_daunsNotColonWitness : daunsNotColonWitness.IsSemiprime := by
  refine ⟨fun htop ↦ vecTwoX_notMem_daunsNotColonWitness (htop.symm ▸ mem_top), fun {r v} hrv ↦ ?_⟩
  by_cases hr0 : r = 0
  · simp [hr0]
  · obtain ⟨h, hh, heq⟩ := mem_daunsNotColonWitness_iff.mp hrv
    have hv0 : r ^ 2 * v 0 = h * 2 := by
      have hcon := congrFun heq 0
      simpa only [vecTwoX_zero, Pi.smul_apply, smul_eq_mul] using hcon
    have hv1 : r ^ 2 * v 1 = h * X := by
      have hcon := congrFun heq 1
      simpa only [vecTwoX_one, Pi.smul_apply, smul_eq_mul] using hcon
    have hcross : r ^ 2 * (X * v 0) = r ^ 2 * (2 * v 1) := by
      calc
        r ^ 2 * (X * v 0) = X * (r ^ 2 * v 0) := by ring
        _ = X * (h * 2) := by rw [hv0]
        _ = 2 * (h * X) := by ring
        _ = 2 * (r ^ 2 * v 1) := by rw [← hv1]
        _ = r ^ 2 * (2 * v 1) := by ring
    have hX2 : X * v 0 = 2 * v 1 := mul_left_cancel₀ (pow_ne_zero 2 hr0) hcross
    obtain ⟨c, hc0, hc1⟩ := eq_smul_two_X_of_X_mul_eq_two_mul hX2
    have hr2c : r ^ 2 * c = h := by
      have h2ne : (2 : ℤ[X]) ≠ 0 := by
        intro h20
        have hev := congrArg (eval 0) h20
        norm_num at hev
      apply mul_right_cancel₀ h2ne
      calc
        r ^ 2 * c * 2 = r ^ 2 * (2 * c) := by ring
        _ = r ^ 2 * v 0 := by rw [← hc0]
        _ = h * 2 := hv0
    have hrc_mem : r * c ∈ Ideal.span {(2 : ℤ[X]), X} := by
      rw [mem_span_two_X_iff]
      have hh_ev : 2 ∣ (r ^ 2 * c).eval 0 :=
        hr2c.symm ▸ eval_zero_even_of_mem_span_two_X hh
      simp only [eval_mul, eval_pow] at hh_ev ⊢
      have hsq_dvd : 2 ∣ (r.eval 0 * c.eval 0) ^ 2 := by
        have heq_sq : (r.eval 0 * c.eval 0) ^ 2 = r.eval 0 ^ 2 * c.eval 0 * c.eval 0 := by ring
        rw [heq_sq]
        exact dvd_mul_of_dvd_left hh_ev (c.eval 0)
      exact Prime.dvd_of_dvd_pow Int.prime_two hsq_dvd
    refine mem_daunsNotColonWitness_iff.mpr ⟨r * c, hrc_mem, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ =>
      change r * v 0 = r * c * 2
      rw [hc0]
      ring
    | ⟨1, _⟩ =>
      change r * v 1 = r * c * X
      rw [hc1]
      ring

/-- The submodule `daunsNotColonWitness` of $\mathbb{Z}[X]^2$ is *not* colon-semiprime, proving
that the converse of `Submodule.IsColonSemiprime.isSemiprime` fails even on finitely generated free
modules. -/
theorem not_isColonSemiprime_daunsNotColonWitness :
    ¬ daunsNotColonWitness.IsColonSemiprime := by
  rw [isColonSemiprime_fin_pi_iff]
  intro hsemi
  refine vecTwoX_notMem_daunsNotColonWitness (hsemi vecTwoX fun i ↦ ?_)
  match i with
  | ⟨0, _⟩ =>
    exact Submodule.smul_mem_smul
      (Ideal.subset_span (Set.mem_insert (2 : ℤ[X]) {X}))
      (mem_span_singleton_self vecTwoX)
  | ⟨1, _⟩ =>
    exact Submodule.smul_mem_smul
      (Ideal.subset_span (Set.mem_insert_of_mem (2 : ℤ[X]) rfl))
      (mem_span_singleton_self vecTwoX)

end SeparatingWitness

end Submodule
