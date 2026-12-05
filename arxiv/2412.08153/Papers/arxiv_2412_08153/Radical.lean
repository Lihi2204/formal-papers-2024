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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2412_08153.Semiprime

import PaperLib.RingTheory.Submodule.Localization
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Prime Radicals, Colon-Semiprime Submodules, and Iterated Radicals (`arXiv:2412.08153`, §2.2)

Lean 4 formalization under standard Lean axioms of Section 2.2 of Masood Aryapoor,
*A new notion of semiprime submodules*
(`SemiPrimeSubmodules.tex`, `arXiv:2412.08153v1`).

For a module $M$ over a commutative ring $R$ and a submodule $N \le M$:
1. The *(prime) radical* $\sqrt{N}$ (`Submodule.primeRadical N`) is the intersection of all prime
   submodules $P \le M$ containing $N$ (with $\sqrt{N} = \top$ when no prime submodule contains $N$,
   which holds automatically for `sInf {P | N ≤ P ∧ P.IsPrime}` in the complete lattice
   `Submodule R M`). A submodule $N$ is *radical* (`Submodule.IsRadicalSubmodule N`) if
   $\sqrt{N} = N$.
2. The *first radical* $N^{(1)}$ (`Submodule.firstRadical N`) is the $R$-submodule of $M$ generated
   by $\{m \in M \mid m \in (N :_R m) M\}$, and the *$i$-th radical* $N^{(i)}$
   (`Submodule.iterRadical N i`) is defined inductively by $N^{(0)} = N$ and
   $N^{(i + 1)} = (N^{(i)})^{(1)}$, forming an ascending chain
   $N \le N^{(1)} \le \cdots \le N^{(i)} \le \cdots$.

We prove both main theorems of the paper (`\label{thm:radical = semiprime}` and
`\label{thm:description of semiprime}`): the prime radical $\sqrt{N}$ is the smallest
colon-semiprime submodule containing $N$ (hence $N$ is colon-semiprime if and only if $N$ is a
radical submodule), and $\sqrt{N} = \bigsqcup_{i \in \mathbb{N}} N^{(i)}$. Both results hold in
standard Lean axioms for arbitrary modules over any commutative ring, generalizing the
finitely generated (`[Module.Finite R M]`) and proper (`N ≠ ⊤`) hypotheses stated in the paper. We
also formalize the dyadic $\mathbb{Z}$-module $M = \{m / 2^n \mid m, n \in \mathbb{Z}\} \le
\mathbb{Q}$ from the unlabelled remark in Section 2.2 (lines 139--145), proving that $M$ is not
finitely generated over $\mathbb{Z}$, that $\{0\} \le M$ is colon-semiprime, and—recording the
remark discrepancy documented in `README.md#formalization-notes`—that $\{0\} \le M$ is itself a
prime submodule so $\sqrt{\{0\}} = \{0\} \neq M$.

## Main declarations

- `Submodule.primeRadical`, `Submodule.primeRadical_def`, `Submodule.IsRadicalSubmodule`,
  `Submodule.isRadicalSubmodule_iff`: prime radical $\sqrt{N}$ and radical submodule predicate
  $\sqrt{N} = N$ (Section 2.2, line 132).
- `Submodule.isLeast_primeRadical_isColonSemiprime`,
  `Submodule.isColonSemiprime_iff_isRadicalSubmodule`,
  `Submodule.exists_isPrime_ge_of_isColonSemiprime_ne_top`: $\sqrt{N}$ is the smallest
  colon-semiprime submodule containing $N$, $N$ is colon-semiprime iff $N$ is radical, and every
  proper colon-semiprime submodule is contained in a prime submodule.
- `Submodule.firstRadical`, `Submodule.iterRadical`, `Submodule.le_firstRadical`,
  `Submodule.iterRadical_mono`: first and iterated radicals $N^{(i)}$ and monotonicity
  $N \le N^{(1)} \le \cdots \le N^{(i)} \le \cdots$ (Section 2.2, lines 148--153).
- `Submodule.primeRadical_eq_iSup_iterRadical`, `Submodule.primeRadical_eq_iSup_succ_iterRadical`,
  `Submodule.iSup_succ_iterRadical_eq`: description $\sqrt{N} = \bigsqcup_i N^{(i)}$ over all
  indices $i \ge 0$ and over positive indices $i \ge 1$.
- `Submodule.dyadicRationals`, `Submodule.not_finite_dyadicRationals`,
  `Submodule.isColonSemiprime_bot_dyadicRationals`, `Submodule.isPrime_bot_dyadicRationals`,
  `Submodule.primeRadical_bot_dyadicRationals_ne_top`: formalization and discrepancy analysis of the
  dyadic $\mathbb{Z}$-module remark (Section 2.2, lines 139--145).
- `Submodule.witnessSubmoduleFinTwoInt`, `Submodule.witnessSubmoduleFinTwoInt_properties`,
  `Submodule.iterRadical_span_eight_int_strict_chain`: intended-domain non-vacuity and multi-step
  iterated-radical witnesses over $\mathbb{Z}^2$ and $\mathbb{Z}$.

## Source correspondence

- `SemiPrimeSubmodules.tex` (`arXiv:2412.08153v1`):
  - Section 2.2, definitions of $\sqrt{N}$ and radical submodules (line 132):
    `Submodule.primeRadical`, `Submodule.IsRadicalSubmodule`.
  - Section 2.2, Theorem 2.6 (`\label{thm:radical = semiprime}`, lines 133--138):
    `Submodule.isLeast_primeRadical_isColonSemiprime`,
    `Submodule.isColonSemiprime_iff_isRadicalSubmodule`,
    `Submodule.exists_isPrime_ge_of_isColonSemiprime_ne_top`.
  - Section 2.2, Remark 2.1 (lines 139--145):
    `Submodule.dyadicRationals`, `Submodule.not_finite_dyadicRationals`,
    `Submodule.isColonSemiprime_bot_dyadicRationals`, `Submodule.isPrime_bot_dyadicRationals`,
    `Submodule.primeRadical_bot_dyadicRationals_ne_top`.
  - Section 2.2, definitions of $N^{(1)}$ and $N^{(i)}$ and ascending chain (lines 148--153):
    `Submodule.firstRadical`, `Submodule.iterRadical`, `Submodule.le_firstRadical`,
    `Submodule.iterRadical_mono`.
  - Section 2.2, Theorem 2.7 (`\label{thm:description of semiprime}`, lines 154--160):
    `Submodule.primeRadical_eq_iSup_iterRadical`,
    `Submodule.primeRadical_eq_iSup_succ_iterRadical`,
    `Submodule.iSup_succ_iterRadical_eq`.

## Formalization Notes

- Section 2.2, Remark 2.1 (`SemiPrimeSubmodules.tex`, lines
  139--145): the remark states that the $\mathbb{Z}$-module
  $M = \{m / 2^n \mid m, n \in \mathbb{Z}\}$ contains no prime submodules and hence the prime
  radical of $\{0\} \le M$ equals $M$. Because $M \le \mathbb{Q}$ is a nonzero torsion-free module
  over the integral domain $\mathbb{Z}$, $\{0\} \le M$ is itself a prime $\mathbb{Z}$-submodule
  (with $(\{0\} :_{\mathbb{Z}} M) = \{0\}$), and every odd prime $p$ also yields a maximal (hence
  prime) submodule $p M < M$; consequently $\sqrt{\{0\}} = \{0\} \neq M$
  (`Submodule.isPrime_bot_dyadicRationals`, `Submodule.primeRadical_bot_dyadicRationals_ne_top`).
  In fact, Theorem 2.6 and Theorem 2.7 hold for arbitrary modules over commutative rings without
  requiring finite generation (`Submodule.isLeast_primeRadical_isColonSemiprime`,
  `Submodule.primeRadical_eq_iSup_iterRadical`). All numbered definitions, propositions, and
  theorems in the paper hold without modification.
-/

@[expose] public section

namespace Submodule

/-! ### Prime radical and radical submodules -/

section PrimeRadicalDefs

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The *(prime) radical* $\sqrt{N}$ of a submodule $N \le M$, defined as the intersection of all
prime submodules of $M$ containing $N$ (defaulting to $\top = M$ when no such prime submodule
exists). -/
noncomputable def primeRadical (N : Submodule R M) : Submodule R M :=
  sInf {P : Submodule R M | N ≤ P ∧ P.IsPrime}

/-- Definitional unfolding of `Submodule.primeRadical`. -/
theorem primeRadical_def (N : Submodule R M) :
    N.primeRadical = sInf {P : Submodule R M | N ≤ P ∧ P.IsPrime} :=
  rfl

@[simp, grind =]
theorem mem_primeRadical_iff {N : Submodule R M} {m : M} :
    m ∈ N.primeRadical ↔ ∀ P : Submodule R M, N ≤ P → P.IsPrime → m ∈ P := by
  simp only [primeRadical, mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every submodule is contained in its prime radical: $N \le \sqrt{N}$. -/
theorem le_primeRadical (N : Submodule R M) : N ≤ N.primeRadical :=
  le_sInf fun _ hP ↦ hP.1

/-- Monotonicity of `Submodule.primeRadical`: $N_1 \le N_2 \implies \sqrt{N_1} \le \sqrt{N_2}$. -/
theorem primeRadical_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    N₁.primeRadical ≤ N₂.primeRadical :=
  sInf_le_sInf fun _ ⟨hN₂, hP⟩ ↦ ⟨h.trans hN₂, hP⟩

/-- If no prime submodule of $M$ contains $N$, then $\sqrt{N} = \top$. -/
theorem primeRadical_eq_top_of_not_exists_isPrime {N : Submodule R M}
    (h : ¬ ∃ P : Submodule R M, N ≤ P ∧ P.IsPrime) : N.primeRadical = ⊤ := by
  have hemp : {P : Submodule R M | N ≤ P ∧ P.IsPrime} = ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hP ↦ h ⟨P, hP⟩
  rw [primeRadical_def, hemp, sInf_empty]

@[simp]
theorem primeRadical_top : (⊤ : Submodule R M).primeRadical = ⊤ :=
  top_unique (le_primeRadical ⊤)

/-- The prime radical $\sqrt{N}$ of any submodule $N \le M$ is colon-semiprime. -/
theorem isColonSemiprime_primeRadical (N : Submodule R M) :
    N.primeRadical.IsColonSemiprime :=
  isColonSemiprime_sInf fun _ hP ↦ hP.2.isColonSemiprime

/-- Every prime submodule equals its own prime radical. -/
theorem IsPrime.primeRadical_eq {P : Submodule R M} (hP : P.IsPrime) :
    P.primeRadical = P :=
  le_antisymm (sInf_le ⟨le_rfl, hP⟩) (le_primeRadical P)

/-- A submodule $N \le M$ is a *radical submodule* if $\sqrt{N} = N$. -/
protected def IsRadicalSubmodule (N : Submodule R M) : Prop :=
  N.primeRadical = N

/-- Definitional unfolding of `Submodule.IsRadicalSubmodule`. -/
theorem isRadicalSubmodule_def {N : Submodule R M} :
    N.IsRadicalSubmodule = (N.primeRadical = N) :=
  rfl

@[simp, grind =]
theorem isRadicalSubmodule_iff {N : Submodule R M} :
    N.IsRadicalSubmodule ↔ N.primeRadical = N :=
  Iff.rfl

/-- Every radical submodule is colon-semiprime. -/
theorem IsRadicalSubmodule.isColonSemiprime {N : Submodule R M}
    (hN : N.IsRadicalSubmodule) : N.IsColonSemiprime := by
  rw [← hN]
  exact isColonSemiprime_primeRadical N

/-- Every prime submodule is a radical submodule. -/
theorem IsPrime.isRadicalSubmodule {P : Submodule R M} (hP : P.IsPrime) :
    P.IsRadicalSubmodule :=
  hP.primeRadical_eq

end PrimeRadicalDefs

/-! ### Zorn–localization engine and Theorem 2.6 (`thm:radical = semiprime`) -/

section RadicalEqSemiprime

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma isColonSemiprime_sSup_of_isChain {C : Set (Submodule R M)}
    (hc : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    (hsemi : ∀ K ∈ C, K.IsColonSemiprime) :
    (sSup C).IsColonSemiprime := by
  have hdir : DirectedOn (· ≤ ·) C := hc.directedOn
  intro m hm
  have hex : ∀ y ∈ ((sSup C).colon {m}) • (⊤ : Submodule R M),
      ∃ K ∈ C, y ∈ (K.colon {m}) • (⊤ : Submodule R M) := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr n hn
      have hrm : r • m ∈ sSup C := mem_colon_singleton.mp hr
      rw [mem_sSup_of_directed hne hdir] at hrm
      obtain ⟨K, hKC, hrK⟩ := hrm
      exact ⟨K, hKC, Submodule.smul_mem_smul (mem_colon_singleton.mpr hrK) hn⟩
    · rintro x z ⟨K₁, hK₁, hx⟩ ⟨K₂, hK₂, hz⟩
      obtain ⟨K, hKC, h₁, h₂⟩ := hdir K₁ hK₁ K₂ hK₂
      have hm₁ : (K₁.colon {m}) • (⊤ : Submodule R M) ≤ (K.colon {m}) • (⊤ : Submodule R M) :=
        Submodule.smul_mono (colon_mono h₁ Set.Subset.rfl) le_rfl
      have hm₂ : (K₂.colon {m}) • (⊤ : Submodule R M) ≤ (K.colon {m}) • (⊤ : Submodule R M) :=
        Submodule.smul_mono (colon_mono h₂ Set.Subset.rfl) le_rfl
      exact ⟨K, hKC, add_mem (hm₁ hx) (hm₂ hz)⟩
  obtain ⟨K, hKC, hmK⟩ := hex m hm
  exact le_sSup hKC (hsemi K hKC hmK)

private lemma isColonSemiprime_localized' {S N' : Type*}
    [CommRing S] [AddCommGroup N'] [Module R N'] [Algebra R S] [Module S N'] [IsScalarTower R S N']
    {U : Submonoid R} [IsLocalization U S] {f : M →ₗ[R] N'} [IsLocalizedModule U f]
    {N : Submodule R M} (hN : N.IsColonSemiprime) :
    (N.localized' S U f).IsColonSemiprime := by
  intro y hy
  obtain ⟨⟨m, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f y
  dsimp only [Function.uncurry_apply_pair] at hy ⊢
  let y₀ := IsLocalizedModule.mk' f m u
  have hex : ∀ z ∈ ((N.localized' S U f).colon {y₀}) • (⊤ : Submodule S N'),
      ∃ w : U, ∃ x : M,
        z = IsLocalizedModule.mk' f x w ∧ x ∈ (N.colon {(w : R) • m}) • (⊤ : Submodule R M) := by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro s hs n _
      obtain ⟨r, v₁, rfl⟩ := IsLocalization.exists_mk'_eq U s
      obtain ⟨⟨n₀, v₂⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f n
      dsimp only [Function.uncurry_apply_pair]
      have hsm : IsLocalization.mk' S r v₁ • y₀ ∈ N.localized' S U f := mem_colon_singleton.mp hs
      have hsm' : IsLocalizedModule.mk' f (r • m) (v₁ * u) ∈ N.localized' S U f := by
        simpa only [y₀, IsLocalizedModule.mk'_smul_mk' S] using hsm
      obtain ⟨v₃, hv₃⟩ := (mk'_mem_localized'_iff (S := S) (U := U) (f := f)).mp hsm'
      let w : U := v₃ * (v₁ * v₂)
      refine ⟨w, ((v₃ : R) * r) • n₀, ?_, ?_⟩
      · have h1 : IsLocalization.mk' S r v₁ • IsLocalizedModule.mk' f n₀ v₂ =
            IsLocalizedModule.mk' f (r • n₀) (v₁ * v₂) :=
          IsLocalizedModule.mk'_smul_mk' S f r n₀ v₁ v₂
        have h2 : IsLocalizedModule.mk' f (((v₃ : R) * r) • n₀) (v₃ * (v₁ * v₂)) =
            IsLocalizedModule.mk' f (r • n₀) (v₁ * v₂) := by
          rw [mul_smul]
          exact IsLocalizedModule.mk'_cancel_left f (r • n₀) v₃ (v₁ * v₂)
        exact h1.trans h2.symm
      · have hcol : (v₃ : R) * r ∈ N.colon {(w : R) • m} := by
          rw [mem_colon_singleton, mul_smul, smul_comm r (w : R) m,
            smul_comm (v₃ : R) (w : R) (r • m)]
          exact N.smul_mem (w : R) hv₃
        exact Submodule.smul_mem_smul hcol mem_top
    · rintro z₁ z₂ ⟨w₁, x₁, rfl, hx₁⟩ ⟨w₂, x₂, rfl, hx₂⟩
      refine ⟨w₁ * w₂, (w₂ : R) • x₁ + (w₁ : R) • x₂, ?_, ?_⟩
      · rw [IsLocalizedModule.mk'_add_mk']
        simp only [Submonoid.smul_def, mul_comm w₁ w₂]
      · have hc₁ : N.colon {(w₁ : R) • m} ≤ N.colon {((w₁ * w₂ : U) : R) • m} := by
          intro r hr
          rw [mem_colon_singleton] at hr ⊢
          rw [Submonoid.coe_mul, mul_comm (w₁ : R) (w₂ : R), mul_smul, smul_comm r (w₂ : R)]
          exact N.smul_mem (w₂ : R) hr
        have hc₂ : N.colon {(w₂ : R) • m} ≤ N.colon {((w₁ * w₂ : U) : R) • m} := by
          intro r hr
          rw [mem_colon_singleton] at hr ⊢
          rw [Submonoid.coe_mul, mul_smul, smul_comm r (w₁ : R)]
          exact N.smul_mem (w₁ : R) hr
        exact add_mem
          (Submodule.smul_mono hc₁ le_rfl (Submodule.smul_mem _ (w₂ : R) hx₁))
          (Submodule.smul_mono hc₂ le_rfl (Submodule.smul_mem _ (w₁ : R) hx₂))
  obtain ⟨w, x, heq, hx⟩ := hex y₀ hy
  obtain ⟨c, hc⟩ := (IsLocalizedModule.mk'_eq_mk'_iff f m x u w).mp heq
  let v : U := c * w
  have hvm : (v : R) • m = ((c : R) * (u : R)) • x := by
    have hc' : (c : R) • (u : R) • x = (c : R) • (w : R) • m := by
      simpa only [Submonoid.smul_def] using hc
    rw [Submonoid.coe_mul, mul_smul, ← hc', mul_smul]
  have hcol : N.colon {(w : R) • m} ≤ N.colon {(v : R) • m} := by
    intro r hr
    rw [mem_colon_singleton] at hr ⊢
    rw [Submonoid.coe_mul, mul_smul, smul_comm r (c : R)]
    exact N.smul_mem (c : R) hr
  have hvm_mem : (v : R) • m ∈ (N.colon {(v : R) • m}) • (⊤ : Submodule R M) := by
    have hcx : ((c : R) * (u : R)) • x ∈ (N.colon {(v : R) • m}) • (⊤ : Submodule R M) :=
      Submodule.smul_mono hcol le_rfl (Submodule.smul_mem _ ((c : R) * (u : R)) hx)
    rwa [← hvm] at hcx
  have hvm_N : (v : R) • m ∈ N := hN hvm_mem
  exact (mk'_mem_localized'_iff (S := S) (U := U) (f := f)).mpr ⟨v, hvm_N⟩

private lemma exists_isCoatom_ge_not_mem_of_isLocalRing {S V : Type*}
    [CommRing S] [IsLocalRing S] [AddCommGroup V] [Module S V]
    {K : Submodule S V} (hmax : IsLocalRing.maximalIdeal S • (⊤ : Submodule S V) ≤ K)
    {v : V} (hv : v ∉ K) :
    ∃ H : Submodule S V, K ≤ H ∧ IsCoatom H ∧ v ∉ H := by
  let T : Set (Submodule S V) := {L | K ≤ L ∧ v ∉ L}
  obtain ⟨H, hH⟩ := zorn_le₀ T (fun C hCT hc ↦ by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨K, ⟨le_rfl, hv⟩, fun _ hz ↦ hz.elim⟩
    · obtain ⟨L₀, hL₀⟩ := hCne
      have hCne' : C.Nonempty := ⟨L₀, hL₀⟩
      refine ⟨sSup C, ⟨(hCT hL₀).1.trans (le_sSup hL₀), ?_⟩, fun _ hz ↦ le_sSup hz⟩
      intro hvSup
      rw [mem_sSup_of_directed hCne' hc.directedOn] at hvSup
      obtain ⟨L, hLC, hvL⟩ := hvSup
      exact (hCT hLC).2 hvL)
  obtain ⟨hKH, hvH⟩ := hH.prop
  refine ⟨H, hKH, ⟨fun htop ↦ hvH (htop.symm ▸ mem_top), fun L hHL ↦ ?_⟩, hvH⟩
  have hvL : v ∈ L := by
    by_contra hvL
    exact hHL.not_ge (hH.2 ⟨hKH.trans hHL.le, hvL⟩ hHL.le)
  refine eq_top_iff'.mpr fun y ↦ ?_
  by_cases hyH : y ∈ H
  · exact hHL.le hyH
  · have hv_hy : v ∈ H ⊔ span S {y} := by
        by_contra hv_hy
        have hle : H ⊔ span S {y} ≤ H :=
          hH.2 ⟨hKH.trans le_sup_left, hv_hy⟩ le_sup_left
        exact hyH (hle (mem_sup_right (mem_span_singleton_self y)))
    obtain ⟨h', hh'H, z', hz', hvy⟩ := mem_sup.mp hv_hy
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hz'
    have ht_unit : IsUnit t := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro ht_max
      have hty : t • y ∈ H := hKH (hmax (Submodule.smul_mem_smul ht_max mem_top))
      exact hvH (hvy ▸ add_mem hh'H hty)
    obtain ⟨u, rfl⟩ := ht_unit
    have htyL : (u : S) • y ∈ L := by
      have hvsub : v - h' ∈ L := sub_mem hvL (hHL.le hh'H)
      have heq : (u : S) • y = v - h' := eq_sub_iff_add_eq'.mpr hvy
      rwa [heq]
    have hyL : ((↑u⁻¹ : S) * (u : S)) • y ∈ L := by
      rw [mul_smul]
      exact L.smul_mem (↑u⁻¹ : S) htyL
    rwa [Units.inv_mul, one_smul] at hyL

/-- Every colon-semiprime submodule $K$ of an $R$-module $M$ contains $\sqrt{K}$ (and hence equals
the intersection of all prime submodules containing $K$). -/
theorem IsColonSemiprime.primeRadical_eq {K : Submodule R M}
    (hK : K.IsColonSemiprime) : K.primeRadical = K := by
  refine le_antisymm ?_ (le_primeRadical K)
  intro m hm
  by_contra hmK
  let S : Set (Submodule R M) := {L | K ≤ L ∧ L.IsColonSemiprime ∧ m ∉ L}
  obtain ⟨Q, hQ⟩ := zorn_le₀ S (fun C hCS hc ↦ by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨K, ⟨le_rfl, hK, hmK⟩, fun _ hz ↦ hz.elim⟩
    · obtain ⟨L₀, hL₀⟩ := hCne
      have hCne' : C.Nonempty := ⟨L₀, hL₀⟩
      refine ⟨sSup C, ⟨(hCS hL₀).1.trans (le_sSup hL₀),
        isColonSemiprime_sSup_of_isChain hc hCne' (fun L hL ↦ (hCS hL).2.1), ?_⟩,
        fun _ hz ↦ le_sSup hz⟩
      intro hmSup
      rw [mem_sSup_of_directed hCne' hc.directedOn] at hmSup
      obtain ⟨L, hLC, hmL⟩ := hmSup
      exact (hCS hLC).2.2 hmL)
  obtain ⟨hKQ, hQsemi, hmQ⟩ := hQ.prop
  have hQm_prime : (Q.colon {m}).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨fun htop ↦ hmQ (by
      have h1 : (1 : R) ∈ Q.colon {m} := htop.symm ▸ Submodule.mem_top
      simpa only [mem_colon_singleton, one_smul] using h1),
      fun {a b} hab ↦ ?_⟩
    by_contra! hnot
    obtain ⟨ha, hb⟩ := hnot
    rw [mem_colon_singleton] at ha hb hab
    let Qa := Q.comap (LinearMap.lsmul R M a)
    have hQQa : Q ≤ Qa := fun z hz ↦ Q.smul_mem a hz
    have hmQa : m ∈ Qa := by
      by_contra hma
      have hlt : Q < Qa := lt_of_le_of_ne hQQa (fun h ↦ hb (by
        have hbm : b • m ∈ Qa := by
          simp only [Qa, mem_comap, LinearMap.lsmul_apply, ← mul_smul]
          exact hab
        exact h ▸ hbm))
      exact hlt.not_ge (hQ.2 ⟨hKQ.trans hQQa, hQsemi.comap_lsmul a, hma⟩ hlt.le)
    exact ha hmQa
  let p : Ideal R := Q.colon {m}
  have _ : p.IsPrime := hQm_prime
  let U : Submonoid R := p.primeCompl
  let Rp := Localization.AtPrime p
  let Mp := LocalizedModule U M
  let fp : M →ₗ[R] Mp := LocalizedModule.mkLinearMap U M
  let Qloc : Submodule Rp Mp := Q.localized' Rp U fp
  have hQloc_semi : Qloc.IsColonSemiprime := isColonSemiprime_localized' hQsemi
  let maxI : Ideal Rp := IsLocalRing.maximalIdeal Rp
  let Kloc : Submodule Rp Mp := Qloc ⊔ maxI • (⊤ : Submodule Rp Mp)
  have hfm_not_Kloc : fp m ∉ Kloc := by
    intro hfm
    obtain ⟨q, hq, t, ht, heq⟩ := mem_sup.mp hfm
    have hmax_le : maxI ≤ Qloc.colon {fp m} := by
      have hmap : Ideal.map (algebraMap R Rp) p = maxI :=
        IsLocalization.AtPrime.map_eq_maximalIdeal p Rp
      rw [← hmap, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, mem_colon_singleton, algebraMap_smul, ← map_smul]
      exact apply_mem_localized'_of_mem (mem_colon_singleton.mp hr)
    have hcol_eq : Qloc.colon {fp m} = Qloc.colon {fp m - q} := by
      ext s
      simp only [mem_colon_singleton, smul_sub]
      exact ⟨fun hs ↦ sub_mem hs (Qloc.smul_mem s hq),
        fun hs ↦ by simpa only [sub_add_cancel] using add_mem hs (Qloc.smul_mem s hq)⟩
    have hsub_mem : fp m - q ∈ (Qloc.colon {fp m - q}) • (⊤ : Submodule Rp Mp) := by
      have hsub : fp m - q = t := sub_eq_of_eq_add' heq.symm
      rw [← hcol_eq, hsub]
      exact Submodule.smul_mono hmax_le le_rfl ht
    have hsub_Qloc : fp m - q ∈ Qloc := hQloc_semi hsub_mem
    have hfm_Qloc : fp m ∈ Qloc := by
      simpa only [sub_add_cancel] using add_mem hsub_Qloc hq
    obtain ⟨u, hu⟩ := (apply_mem_localized'_iff (S := Rp) (U := U) (f := fp)).mp hfm_Qloc
    exact u.2 (mem_colon_singleton.mpr hu)
  obtain ⟨Hloc, hKH, hHcoatom, hfm_not_H⟩ :=
    exists_isCoatom_ge_not_mem_of_isLocalRing (le_sup_right : maxI • ⊤ ≤ Kloc) hfm_not_Kloc
  have hHprime : Hloc.IsPrime := IsPrime.of_isCoatom hHcoatom
  let P : Submodule R M := (Hloc.restrictScalars R).comap fp
  have hPprime : P.IsPrime := hHprime.comap_restrictScalars U fp
  have hKP : K ≤ P := by
    intro z hz
    change fp z ∈ Hloc
    exact hKH (mem_sup_left (apply_mem_localized'_of_mem (hKQ hz)))
  have hmP : m ∈ P := mem_primeRadical_iff.mp hm P hKP hPprime
  exact hfm_not_H hmP

/-- For any submodule $N$ of an $R$-module $M$ over a commutative ring $R$, the prime radical
$\sqrt{N}$ is the smallest colon-semiprime submodule of $M$ containing $N$. -/
theorem isLeast_primeRadical_isColonSemiprime (N : Submodule R M) :
    IsLeast {K : Submodule R M | N ≤ K ∧ K.IsColonSemiprime} N.primeRadical :=
  ⟨⟨le_primeRadical N, isColonSemiprime_primeRadical N⟩,
    fun _ ⟨hNK, hKsemi⟩ ↦ hKsemi.primeRadical_eq ▸ primeRadical_mono hNK⟩

/-- A submodule $N$ of an $R$-module $M$ over a commutative ring $R$ is colon-semiprime if and only
if $N$ is a radical submodule ($\sqrt{N} = N$). -/
theorem isColonSemiprime_iff_isRadicalSubmodule {N : Submodule R M} :
    N.IsColonSemiprime ↔ N.IsRadicalSubmodule :=
  ⟨IsColonSemiprime.primeRadical_eq, IsRadicalSubmodule.isColonSemiprime⟩

/-- For any proper colon-semiprime submodule $N$ of an $R$-module $M$ over a commutative ring $R$,
there exists a prime submodule $P \le M$ containing $N$. -/
theorem exists_isPrime_ge_of_isColonSemiprime_ne_top {N : Submodule R M}
    (hN : N.IsColonSemiprime) (hne : N ≠ ⊤) :
    ∃ P : Submodule R M, N ≤ P ∧ P.IsPrime := by
  by_contra hno
  exact hne (hN.primeRadical_eq.symm.trans (primeRadical_eq_top_of_not_exists_isPrime hno))

end RadicalEqSemiprime

/-! ### First and iterated radicals and Theorem 2.7 (`thm:description of semiprime`) -/

section IteratedRadicals

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The *first radical* $N^{(1)}$ of a submodule $N \le M$, defined as the $R$-submodule of $M$
generated by $\{m \in M \mid m \in (N :_R m) M\}$. -/
def firstRadical (N : Submodule R M) : Submodule R M :=
  span R {m : M | m ∈ (N.colon {m}) • (⊤ : Submodule R M)}

/-- Definitional unfolding of `Submodule.firstRadical`. -/
theorem firstRadical_def (N : Submodule R M) :
    N.firstRadical = span R {m : M | m ∈ (N.colon {m}) • (⊤ : Submodule R M)} :=
  rfl

/-- If $m \in (N :_R m) M$, then $m$ belongs to the first radical $N^{(1)}$. -/
theorem mem_firstRadical_of_mem_colon_smul_top {N : Submodule R M} {m : M}
    (hm : m ∈ (N.colon {m}) • (⊤ : Submodule R M)) : m ∈ N.firstRadical :=
  subset_span hm

/-- Every submodule is contained in its first radical: $N \le N^{(1)}$. -/
theorem le_firstRadical (N : Submodule R M) : N ≤ N.firstRadical := by
  intro m hm
  apply mem_firstRadical_of_mem_colon_smul_top
  have h1 : (1 : R) ∈ N.colon {m} := by simpa only [mem_colon_singleton, one_smul] using hm
  simpa only [one_smul] using Submodule.smul_mem_smul h1 (mem_top : m ∈ ⊤)

/-- Monotonicity of `Submodule.firstRadical`: $N_1 \le N_2 \implies N_1^{(1)} \le N_2^{(1)}$. -/
theorem firstRadical_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    N₁.firstRadical ≤ N₂.firstRadical := by
  rw [firstRadical_def, span_le]
  intro m hm
  exact mem_firstRadical_of_mem_colon_smul_top
    (Submodule.smul_mono (colon_mono h Set.Subset.rfl) le_rfl hm)

/-- A submodule $N \le M$ is colon-semiprime if and only if $N^{(1)} = N$. -/
@[simp]
theorem firstRadical_eq_self_iff {N : Submodule R M} :
    N.firstRadical = N ↔ N.IsColonSemiprime := by
  refine ⟨fun heq m hm ↦ heq ▸ mem_firstRadical_of_mem_colon_smul_top hm, fun hN ↦ ?_⟩
  refine le_antisymm ?_ (le_firstRadical N)
  rw [firstRadical_def, span_le]
  intro m hm
  exact hN hm

/-- The *$i$-th radical* $N^{(i)}$ of a submodule $N \le M$, defined recursively by
$N^{(0)} = N$ and $N^{(i + 1)} = (N^{(i)})^{(1)}$. -/
def iterRadical (N : Submodule R M) : ℕ → Submodule R M
  | 0 => N
  | i + 1 => (iterRadical N i).firstRadical

/-- Definitional unfolding of `Submodule.iterRadical` at $0$ and $i + 1$. -/
theorem iterRadical_def (N : Submodule R M) (i : ℕ) :
    N.iterRadical i =
      match i with
      | 0 => N
      | j + 1 => (N.iterRadical j).firstRadical := by
  cases i <;> rfl

@[simp]
theorem iterRadical_zero (N : Submodule R M) : N.iterRadical 0 = N :=
  rfl

theorem iterRadical_one (N : Submodule R M) : N.iterRadical 1 = N.firstRadical :=
  rfl

@[simp]
theorem iterRadical_succ (N : Submodule R M) (i : ℕ) :
    N.iterRadical (i + 1) = (N.iterRadical i).firstRadical :=
  rfl

/-- Each step in the iterated radical sequence increases: $N^{(i)} \le N^{(i + 1)}$. -/
theorem le_iterRadical_succ (N : Submodule R M) (i : ℕ) :
    N.iterRadical i ≤ N.iterRadical (i + 1) :=
  le_firstRadical (N.iterRadical i)

/-- The iterated radicals form an ascending chain
$N = N^{(0)} \le N^{(1)} \le \cdots \le N^{(i)} \le \cdots$. -/
theorem iterRadical_mono (N : Submodule R M) : Monotone N.iterRadical :=
  monotone_nat_of_le_succ (le_iterRadical_succ N)

/-- Every submodule $N$ is contained in its $i$-th radical $N^{(i)}$. -/
theorem le_iterRadical (N : Submodule R M) (i : ℕ) : N ≤ N.iterRadical i :=
  N.iterRadical_mono (Nat.zero_le i)

/-- If $K \le M$ is colon-semiprime and $N \le K$, then $N^{(i)} \le K$ for all
$i \in \mathbb{N}$. -/
theorem iterRadical_le_of_isColonSemiprime {N K : Submodule R M}
    (hNK : N ≤ K) (hK : K.IsColonSemiprime) (i : ℕ) : N.iterRadical i ≤ K := by
  induction i with
  | zero => exact hNK
  | succ i ih => exact (firstRadical_mono ih).trans_eq (firstRadical_eq_self_iff.mpr hK)

/-- The ascending union $\bigsqcup_{i \in \mathbb{N}} N^{(i)}$ is a submodule whose set of elements
is literally $\bigcup_{i \in \mathbb{N}} N^{(i)}$. -/
theorem coe_iSup_iterRadical (N : Submodule R M) :
    ((⨆ i : ℕ, N.iterRadical i : Submodule R M) : Set M) =
      ⋃ i : ℕ, (N.iterRadical i : Set M) := by
  ext m
  simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact mem_iSup_of_directed _ N.iterRadical_mono.directed_le

/-- The union $\bigsqcup_{i \in \mathbb{N}} N^{(i)}$ of the iterated radicals of $N$ is
colon-semiprime. -/
theorem isColonSemiprime_iSup_iterRadical (N : Submodule R M) :
    (⨆ i : ℕ, N.iterRadical i).IsColonSemiprime := by
  intro m hm
  have hdir : Directed (· ≤ ·) N.iterRadical := N.iterRadical_mono.directed_le
  have hex : ∀ y ∈ ((⨆ i : ℕ, N.iterRadical i).colon {m}) • (⊤ : Submodule R M),
      ∃ n : ℕ, y ∈ ((N.iterRadical n).colon {m}) • (⊤ : Submodule R M) := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr z hz
      have hrm : r • m ∈ ⨆ i : ℕ, N.iterRadical i := mem_colon_singleton.mp hr
      rw [mem_iSup_of_directed _ hdir] at hrm
      obtain ⟨n, hrn⟩ := hrm
      exact ⟨n, Submodule.smul_mem_smul (mem_colon_singleton.mpr hrn) hz⟩
    · rintro x z ⟨n₁, hx⟩ ⟨n₂, hz⟩
      refine ⟨max n₁ n₂, ?_⟩
      have hm₁ : ((N.iterRadical n₁).colon {m}) • (⊤ : Submodule R M) ≤
          ((N.iterRadical (max n₁ n₂)).colon {m}) • (⊤ : Submodule R M) :=
        Submodule.smul_mono
          (colon_mono (N.iterRadical_mono (le_max_left n₁ n₂)) Set.Subset.rfl) le_rfl
      have hm₂ : ((N.iterRadical n₂).colon {m}) • (⊤ : Submodule R M) ≤
          ((N.iterRadical (max n₁ n₂)).colon {m}) • (⊤ : Submodule R M) :=
        Submodule.smul_mono
          (colon_mono (N.iterRadical_mono (le_max_right n₁ n₂)) Set.Subset.rfl) le_rfl
      exact add_mem (hm₁ hx) (hm₂ hz)
  obtain ⟨n, hmn⟩ := hex m hm
  exact le_iSup N.iterRadical (n + 1) (mem_firstRadical_of_mem_colon_smul_top hmn)

/-- For any submodule $N$ of an $R$-module $M$ over a commutative ring $R$, the prime radical of $N$
equals the union of its iterated radicals: $\sqrt{N} = \bigsqcup_{i \in \mathbb{N}} N^{(i)}$. -/
theorem primeRadical_eq_iSup_iterRadical (N : Submodule R M) :
    N.primeRadical = ⨆ i : ℕ, N.iterRadical i := by
  refine le_antisymm ?_ ?_
  · exact (isLeast_primeRadical_isColonSemiprime N).2
      ⟨le_iSup N.iterRadical 0, isColonSemiprime_iSup_iterRadical N⟩
  · exact iSup_le (iterRadical_le_of_isColonSemiprime (le_primeRadical N)
      (isColonSemiprime_primeRadical N))

/-- Indexing the union over positive indices $i \ge 1$ (`i + 1`) yields the same submodule
$\bigsqcup_{i \in \mathbb{N}} N^{(i + 1)} = \bigsqcup_{i \in \mathbb{N}} N^{(i)}$ because
$N = N^{(0)} \le N^{(1)}$. -/
theorem iSup_succ_iterRadical_eq (N : Submodule R M) :
    (⨆ i : ℕ, N.iterRadical (i + 1)) = ⨆ i : ℕ, N.iterRadical i := by
  refine le_antisymm (iSup_le fun i ↦ le_iSup N.iterRadical (i + 1)) (iSup_le ?_)
  rintro (_ | i)
  · exact (le_firstRadical N).trans (le_iSup (fun j ↦ N.iterRadical (j + 1)) 0)
  · exact le_iSup (fun j ↦ N.iterRadical (j + 1)) i

/-- Positive-index version $\sqrt{N} = \bigsqcup_{i \ge 1} N^{(i)}$ for any submodule $N$ of an
$R$-module $M$ over a commutative ring $R$. -/
theorem primeRadical_eq_iSup_succ_iterRadical (N : Submodule R M) :
    N.primeRadical = ⨆ i : ℕ, N.iterRadical (i + 1) := by
  rw [iSup_succ_iterRadical_eq, primeRadical_eq_iSup_iterRadical]

end IteratedRadicals

/-! ### Dyadic $\mathbb{Z}$-module remark and intended-domain witnesses -/

section DyadicRemarkAndWitnesses

/-- The $\mathbb{Z}$-submodule $M = \{m / 2^n \mid m, n \in \mathbb{Z}\} \le \mathbb{Q}$. -/
def dyadicRationals : Submodule ℤ ℚ where
  carrier := {x : ℚ | ∃ m n : ℤ, x = (m : ℚ) / (2 : ℚ) ^ n}
  add_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    refine ⟨m₁ * 2 ^ (max n₁ n₂ - n₁).toNat + m₂ * 2 ^ (max n₁ n₂ - n₂).toNat, max n₁ n₂, ?_⟩
    push_cast
    have h1 : (2 : ℚ) ^ (max n₁ n₂ - n₁).toNat = (2 : ℚ) ^ (max n₁ n₂ - n₁) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_left n₁ n₂))]
    have h2 : (2 : ℚ) ^ (max n₁ n₂ - n₂).toNat = (2 : ℚ) ^ (max n₁ n₂ - n₂) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_right n₁ n₂))]
    rw [h1, h2, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
    have hnem : (2 : ℚ) ^ max n₁ n₂ ≠ 0 := zpow_ne_zero (max n₁ n₂) (by norm_num)
    have eq1 : (m₁ : ℚ) * ((2 : ℚ) ^ max n₁ n₂ / (2 : ℚ) ^ n₁) / (2 : ℚ) ^ max n₁ n₂ =
        (m₁ : ℚ) / (2 : ℚ) ^ n₁ := by
      rw [mul_div_assoc, div_right_comm, div_self hnem, mul_one_div]
    have eq2 : (m₂ : ℚ) * ((2 : ℚ) ^ max n₁ n₂ / (2 : ℚ) ^ n₂) / (2 : ℚ) ^ max n₁ n₂ =
        (m₂ : ℚ) / (2 : ℚ) ^ n₂ := by
      rw [mul_div_assoc, div_right_comm, div_self hnem, mul_one_div]
    rw [add_div, eq1, eq2]
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨m, n, rfl⟩
    exact ⟨c * m, n, by simp [zsmul_eq_mul, mul_div_assoc]⟩

/-- Definitional unfolding of `Submodule.dyadicRationals`. -/
theorem dyadicRationals_def :
    (dyadicRationals : Set ℚ) = {x : ℚ | ∃ m n : ℤ, x = (m : ℚ) / (2 : ℚ) ^ n} :=
  rfl

@[simp, grind =]
theorem mem_dyadicRationals_iff {x : ℚ} :
    x ∈ dyadicRationals ↔ ∃ m n : ℤ, x = (m : ℚ) / (2 : ℚ) ^ n :=
  Iff.rfl

instance instNontrivialDyadicRationals : Nontrivial dyadicRationals :=
  ⟨⟨0, dyadicRationals.zero_mem⟩, ⟨1, 1, 0, by simp⟩, fun h ↦ by
    have h1 : (0 : ℚ) = 1 := congrArg Subtype.val h
    norm_num at h1⟩

/-- The dyadic $\mathbb{Z}$-module $M = \{m / 2^n \mid m, n \in \mathbb{Z}\}$ is not finitely
generated over $\mathbb{Z}$. -/
theorem not_finite_dyadicRationals : ¬ Module.Finite ℤ dyadicRationals := by
  intro hfin
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := dyadicRationals)
  have hex : ∀ s : dyadicRationals, ∃ k : ℕ, ∃ a : ℤ, (s : ℚ) * (2 : ℚ) ^ k = a := by
    rintro ⟨_, m, n, rfl⟩
    refine ⟨n.toNat, m * 2 ^ (-n).toNat, ?_⟩
    rcases le_total 0 n with hn | hn
    · have h0 : (-n).toNat = 0 := Int.toNat_of_nonpos (neg_nonpos.mpr hn)
      have h1 : (2 : ℚ) ^ n.toNat = (2 : ℚ) ^ n := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hn]
      rw [h0, pow_zero, mul_one, h1, div_mul_cancel₀ _ (zpow_ne_zero n (by norm_num))]
    · have h0 : n.toNat = 0 := Int.toNat_of_nonpos hn
      have h1 : (2 : ℚ) ^ (-n).toNat = (2 : ℚ) ^ (-n) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hn)]
      push_cast
      rw [h0, pow_zero, mul_one, h1, zpow_neg, div_eq_mul_inv]
  choose k fk hfk using hex
  classical
  let K : ℕ := S.sup k
  have hmem_int : ∀ x ∈ span ℤ (S : Set dyadicRationals), ∃ a : ℤ, (x : ℚ) * (2 : ℚ) ^ K = a := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro s hs
      have hk : k s ≤ K := Finset.le_sup hs
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨fk s * 2 ^ d, ?_⟩
      push_cast
      rw [hd, pow_add, ← mul_assoc, hfk s]
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by push_cast; rw [← ha, ← hb]; ring⟩
    · rintro c x _ ⟨a, ha⟩
      refine ⟨c * a, ?_⟩
      push_cast
      change ((c : ℚ) * (x : ℚ)) * (2 : ℚ) ^ K = (c : ℚ) * (a : ℚ)
      rw [mul_assoc, ha]
  let bad : dyadicRationals :=
    ⟨1 / (2 : ℚ) ^ (K + 1 : ℕ), 1, ((K + 1 : ℕ) : ℤ), by rw [zpow_natCast]; simp⟩
  obtain ⟨a, ha⟩ := hmem_int bad (hS.symm ▸ mem_top)
  have hpow : (1 / (2 : ℚ) ^ (K + 1 : ℕ)) * (2 : ℚ) ^ K = 1 / 2 := by
    have hK0 : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    rw [pow_succ, one_div_mul_eq_div, div_mul_eq_div_div_swap, div_right_comm, div_self hK0]
  have hhalf : (1 / 2 : ℚ) = a := hpow.symm.trans ha
  have h2 : (1 : ℚ) = 2 * (a : ℚ) := by
    have hmul := congrArg (fun q : ℚ ↦ 2 * q) hhalf
    norm_num at hmul
    exact hmul
  have h2z : (1 : ℤ) = 2 * a := by exact_mod_cast h2
  omega

/-- Because `dyadicRationals` is a nontrivial torsion-free module over the domain $\mathbb{Z}$, its
zero submodule $\{0\}$ is a prime $\mathbb{Z}$-submodule. -/
theorem isPrime_bot_dyadicRationals : (⊥ : Submodule ℤ dyadicRationals).IsPrime :=
  isPrime_bot_of_isTorsionFree

/-- The zero submodule of `dyadicRationals` is colon-semiprime. -/
theorem isColonSemiprime_bot_dyadicRationals :
    (⊥ : Submodule ℤ dyadicRationals).IsColonSemiprime :=
  isPrime_bot_dyadicRationals.isColonSemiprime

/-- Because $\{0\} \le \mathrm{dyadicRationals}$ is prime, its prime radical equals $\{0\}$ and is
strictly proper (`≠ ⊤`). -/
theorem primeRadical_bot_dyadicRationals_ne_top :
    (⊥ : Submodule ℤ dyadicRationals).primeRadical ≠ ⊤ := by
  rw [isPrime_bot_dyadicRationals.primeRadical_eq]
  exact isPrime_bot_dyadicRationals.ne_top

/-! ### Non-degenerate intended-domain witnesses -/

/-- A proper, nonzero submodule $N = \{(x, y) \in \mathbb{Z}^2 \mid 4 \mid x \wedge 6 \mid y\}$ of
the finitely generated rank-2 free module $\mathbb{Z}^2$ (`Fin 2 → ℤ`). -/
def witnessSubmoduleFinTwoInt : Submodule ℤ (Fin 2 → ℤ) where
  carrier := {v : Fin 2 → ℤ | 4 ∣ v 0 ∧ 6 ∣ v 1}
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  zero_mem' := ⟨dvd_zero 4, dvd_zero 6⟩
  smul_mem' c _ hv := ⟨dvd_mul_of_dvd_right hv.1 c, dvd_mul_of_dvd_right hv.2 c⟩

/-- Definitional unfolding of `Submodule.witnessSubmoduleFinTwoInt`. -/
theorem witnessSubmoduleFinTwoInt_def :
    (witnessSubmoduleFinTwoInt : Set (Fin 2 → ℤ)) = {v : Fin 2 → ℤ | 4 ∣ v 0 ∧ 6 ∣ v 1} :=
  rfl

@[simp, grind =]
theorem mem_witnessSubmoduleFinTwoInt_iff {v : Fin 2 → ℤ} :
    v ∈ witnessSubmoduleFinTwoInt ↔ 4 ∣ v 0 ∧ 6 ∣ v 1 :=
  Iff.rfl

/-- Concrete intended-domain joint non-vacuity witness on the finitely generated module
$\mathbb{Z}^2$: `witnessSubmoduleFinTwoInt` is nonzero, proper (`≠ ⊤`), and not colon-semiprime,
and its prime radical is a proper colon-semiprime submodule strictly containing
`witnessSubmoduleFinTwoInt`. -/
theorem witnessSubmoduleFinTwoInt_properties :
    Module.Finite ℤ (Fin 2 → ℤ) ∧
      witnessSubmoduleFinTwoInt ≠ ⊥ ∧
      witnessSubmoduleFinTwoInt ≠ ⊤ ∧
      ¬ witnessSubmoduleFinTwoInt.IsColonSemiprime ∧
      witnessSubmoduleFinTwoInt < witnessSubmoduleFinTwoInt.primeRadical ∧
      witnessSubmoduleFinTwoInt.primeRadical ≠ ⊤ := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : (fun i : Fin 2 ↦ if i = 0 then (4 : ℤ) else 0) ∈ witnessSubmoduleFinTwoInt :=
      ⟨dvd_refl 4, dvd_zero 6⟩
    rw [hbot, mem_bot] at hmem
    have h40 := congrFun hmem 0
    norm_num at h40
  · intro htop
    have hmem : (fun _ : Fin 2 ↦ (1 : ℤ)) ∈ witnessSubmoduleFinTwoInt := htop.symm ▸ mem_top
    have h41 : (4 : ℤ) ∣ 1 := hmem.1
    omega
  · rw [isColonSemiprime_fin_pi_iff]
    intro hsemi
    let v : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0
    have hv : v ∈ witnessSubmoduleFinTwoInt := hsemi v fun i ↦ by
      match i with
      | ⟨0, _⟩ => exact ⟨⟨1, rfl⟩, dvd_zero 6⟩
      | ⟨1, _⟩ => exact ⟨dvd_zero 4, dvd_zero 6⟩
    have h42 : (4 : ℤ) ∣ 2 := hv.1
    omega
  · refine lt_of_le_of_ne (le_primeRadical _) fun heq ↦ ?_
    have hrad : witnessSubmoduleFinTwoInt.IsRadicalSubmodule := heq.symm
    have hsemi := hrad.isColonSemiprime
    rw [isColonSemiprime_fin_pi_iff] at hsemi
    let v : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0
    have hv : v ∈ witnessSubmoduleFinTwoInt := hsemi v fun i ↦ by
      match i with
      | ⟨0, _⟩ => exact ⟨⟨1, rfl⟩, dvd_zero 6⟩
      | ⟨1, _⟩ => exact ⟨dvd_zero 4, dvd_zero 6⟩
    have h42 : (4 : ℤ) ∣ 2 := hv.1
    omega
  · let P : Submodule ℤ (Fin 2 → ℤ) :=
      Submodule.comap (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0)
        (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ)
    have hPprime : P.IsPrime := by
      rw [isPrime_comap_iff_of_surjective (LinearMap.proj_surjective (0 : Fin 2)),
        isPrime_iff_idealIsPrime, Ideal.span_singleton_prime (by decide)]
      exact Int.prime_two
    have hNP : witnessSubmoduleFinTwoInt ≤ P := by
      intro v hv
      change v 0 ∈ Ideal.span {(2 : ℤ)}
      rw [Ideal.mem_span_singleton]
      exact dvd_trans ⟨2, rfl⟩ hv.1
    intro htop
    have hrad_le : witnessSubmoduleFinTwoInt.primeRadical ≤ P := sInf_le ⟨hNP, hPprime⟩
    exact hPprime.ne_top (top_unique (htop ▸ hrad_le))

private lemma mem_colon_self_smul_top_ideal_iff {R : Type*} [CommRing R] {I : Ideal R} {m : R} :
    m ∈ ((I : Submodule R R).colon {m}) • (⊤ : Submodule R R) ↔ m ^ 2 ∈ I := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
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
    rw [sq]
    exact hmul m hm
  · have hmem : m ∈ (I : Submodule R R).colon {m} := by
      rw [mem_colon_singleton, smul_eq_mul, ← sq]
      exact hm
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem_smul hmem (mem_top : (1 : R) ∈ ⊤)

/-- Multi-step witness on $N = 8\mathbb{Z} \le \mathbb{Z}$: the iterated radicals satisfy the
strict chain $8\mathbb{Z} = N^{(0)} < 4\mathbb{Z} = N^{(1)} < 2\mathbb{Z} = N^{(2)} = \sqrt{N} <
\top$, showing that a single application of `Submodule.firstRadical` does not in general reach
`Submodule.primeRadical`. -/
theorem iterRadical_span_eight_int_strict_chain :
    let N : Submodule ℤ ℤ := Ideal.span {(8 : ℤ)}
    N.iterRadical 0 < N.iterRadical 1 ∧
      N.iterRadical 1 < N.iterRadical 2 ∧
      N.iterRadical 2 = N.primeRadical ∧
      N.primeRadical < ⊤ := by
  dsimp only
  let N8 : Submodule ℤ ℤ := Ideal.span {(8 : ℤ)}
  let N4 : Submodule ℤ ℤ := Ideal.span {(4 : ℤ)}
  let N2 : Submodule ℤ ℤ := Ideal.span {(2 : ℤ)}
  have h1 : N8.firstRadical = N4 := by
    refine le_antisymm ?_ ?_
    · rw [firstRadical_def, span_le]
      intro m hm
      rw [Set.mem_ofPred_eq, mem_colon_self_smul_top_ideal_iff] at hm
      change m ^ 2 ∈ Ideal.span {(8 : ℤ)} at hm
      rw [Ideal.mem_span_singleton] at hm
      change m ∈ (Ideal.span {(4 : ℤ)} : Set ℤ)
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      obtain ⟨k, hk⟩ := hm
      have h2m : 2 ∣ m := Prime.dvd_of_dvd_pow Int.prime_two ⟨4 * k, by
        rw [hk]
        ring⟩
      obtain ⟨a, rfl⟩ := h2m
      have h2a : (2 : ℤ) ∣ a := by
        refine Prime.dvd_of_dvd_pow Int.prime_two (n := 2) ⟨k, ?_⟩
        have hsq : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
        rw [hsq] at hk
        exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by linarith)
      obtain ⟨b, rfl⟩ := h2a
      exact ⟨b, by ring⟩
    · change Ideal.span {(4 : ℤ)} ≤ N8.firstRadical
      rw [Ideal.span_le]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      apply mem_firstRadical_of_mem_colon_smul_top
      rw [mem_colon_self_smul_top_ideal_iff]
      change (4 : ℤ) ^ 2 ∈ Ideal.span {(8 : ℤ)}
      rw [Ideal.mem_span_singleton]
      exact ⟨2, by norm_num⟩
  have h2 : N4.firstRadical = N2 := by
    refine le_antisymm ?_ ?_
    · rw [firstRadical_def, span_le]
      intro m hm
      rw [Set.mem_ofPred_eq, mem_colon_self_smul_top_ideal_iff] at hm
      change m ^ 2 ∈ Ideal.span {(4 : ℤ)} at hm
      rw [Ideal.mem_span_singleton] at hm
      change m ∈ (Ideal.span {(2 : ℤ)} : Set ℤ)
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      obtain ⟨k, hk⟩ := hm
      exact Prime.dvd_of_dvd_pow Int.prime_two ⟨2 * k, by
        rw [hk]
        ring⟩
    · change Ideal.span {(2 : ℤ)} ≤ N4.firstRadical
      rw [Ideal.span_le]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      apply mem_firstRadical_of_mem_colon_smul_top
      rw [mem_colon_self_smul_top_ideal_iff]
      change (2 : ℤ) ^ 2 ∈ Ideal.span {(4 : ℤ)}
      rw [Ideal.mem_span_singleton]
      exact ⟨1, by norm_num⟩
  have h2prime : N2.IsPrime := by
    rw [isPrime_iff_idealIsPrime, Ideal.span_singleton_prime (by decide)]
    exact Int.prime_two
  have hrad : N8.primeRadical = N2 := by
    refine le_antisymm ?_ ?_
    · refine sInf_le ⟨?_, h2prime⟩
      change Ideal.span {(8 : ℤ)} ≤ Ideal.span {(2 : ℤ)}
      rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨4, by norm_num⟩
    · rw [← h2, ← h1]
      exact iterRadical_le_of_isColonSemiprime (le_primeRadical N8)
        (isColonSemiprime_primeRadical N8) 2
  have hstep1 : N8.iterRadical 1 = N4 := h1
  have hstep2 : N8.iterRadical 2 = N2 := by
    rw [iterRadical_succ, hstep1, h2]
  refine ⟨?_, ?_, hstep2.trans hrad.symm, ?_⟩
  · rw [iterRadical_zero, hstep1]
    refine lt_of_le_of_ne (by rw [← h1]; exact le_firstRadical N8) fun heq ↦ ?_
    have h48 : (4 : ℤ) ∈ Ideal.span {(8 : ℤ)} := by
      have h44 : (4 : ℤ) ∈ N4 := Ideal.subset_span (Set.mem_singleton 4)
      exact heq ▸ h44
    rw [Ideal.mem_span_singleton] at h48
    omega
  · rw [hstep1, hstep2]
    refine lt_of_le_of_ne (by rw [← h2]; exact le_firstRadical N4) fun heq ↦ ?_
    have h24 : (2 : ℤ) ∈ N4 := by
      have h22 : (2 : ℤ) ∈ N2 := Ideal.subset_span (Set.mem_singleton 2)
      exact heq ▸ h22
    change (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} at h24
    rw [Ideal.mem_span_singleton] at h24
    omega
  · rw [hrad]
    exact lt_top_iff_ne_top.mpr h2prime.ne_top

end DyadicRemarkAndWitnesses

end Submodule
