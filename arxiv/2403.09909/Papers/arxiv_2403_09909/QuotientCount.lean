module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2403_09909.Defs

import PaperLib.NumberTheory.Padics.HaarMatrix
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nakayama
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Flag Quotient Count, $p$-Adic Module Structure, and Nakayama Surjection Formula

Formalization of Section 3 Lemma 3.1 and finite $\mathbb{Z}_p$-module
prerequisites for Yifeng Huang, *Cokernels of random matrix products and flag Cohen--Lenstra
heuristic* (`arXiv:2403.09909`):

- **Finite $\mathbb{Z}_p$-module $p$-group structure and step exponents**: every finite
  $\mathbb{Z}_p$-module is an additive $p$-group of order $p^{v_p(|G|)}$, giving exact step ratios
  $|G_j| / |G_{j-1}| = p^{n_j(\mathbf{G})}$ and $\sum_{j=1}^k n_j(\mathbf{G}) = v_p(|G_k|)$.
- **Nakayama surjectivity criterion and surjection count**: a $\mathbb{Z}_p$-linear map
  $\mathbb{Z}_p^n \to G$ onto a finitely generated $\mathbb{Z}_p$-module $G$ is surjective iff its
  reduction modulo $p$ is surjective, giving the exact cardinality
  $|\mathrm{Surj}(\mathbb{Z}_p^n, G)| = |G|^n \prod_{i=n-r(G)+1}^n (1 - p^{-i})$.
- **Lemma 3.1 and finiteness of bounded flag classes**: the free
  action of $\mathrm{Aut}(\mathbf{G})$ on $\mathrm{Surj}(R^n, \mathbf{G})$ identifies the orbit
  space canonically with $\{\mathcal{F} \in \mathcal{F}l_k(R^n) : R^n / \mathcal{F} \simeq
  \mathbf{G}\}$, yielding the exact count of injective flags with a given finite quotient flag
  over $\mathbb{Z}_p$, finiteness of flags with prescribed step exponents, and countability of
  finite flag classes.

## Main declarations

- `isAddPGroup_of_finite_padicInt`, `natCard_eq_pow_factorization_of_finite_padicInt`,
  `FlagClass.objCard_step_dvd`, `FlagClass.pow_stepExp`, `FlagClass.objCard_step_ratio`,
  `FlagClass.prod_pow_stepExp`, `FlagClass.sum_stepExp_eq_factorization`.
- `natCard_modPQuot`, `padicRank_le_factorization`, `surjective_iff_comp_modPQuotMk`,
  `natCard_surj_padicInt_eq_int`, `natCard_surj_padicInt`, `natCard_surj_padicInt_eq_zero_of_lt`.
- `finite_injFlag_equiv`, `finite_injFlag_toFlagClass_eq`, `orbitEquivInjFlag`,
  `natCard_injFlag_equiv_mul_aut`, `natCard_injFlag_quotFlag_equiv`,
  `natCard_injFlag_toFlagClass_eq`, `natCard_injFlag_toFlagClass_eq_zero_of_lt_rank`,
  `finite_flagClass_stepExp_eq`, `countable_flagClass_isFinite`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 1.4 (`p^{n_i(\mathbf{G})} := |G_i|/|G_{i-1}|`): `FlagClass.pow_stepExp`,
    `FlagClass.objCard_step_ratio`, `FlagClass.prod_pow_stepExp`,
    `FlagClass.sum_stepExp_eq_factorization`.
  - Section 3 Lemma 3.1: `surjective_iff_comp_modPQuotMk`,
    `natCard_surj_padicInt`, `orbitEquivInjFlag`, `natCard_injFlag_equiv_mul_aut`,
    `natCard_injFlag_quotFlag_equiv`, `natCard_injFlag_toFlagClass_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open scoped Pointwise

/-! ### 1. Finite $\mathbb{Z}_p$-Module $p$-Group Structure and Step Exponents -/

/-- Every finite $\mathbb{Z}_p$-module is an additive $p$-group. -/
theorem isAddPGroup_of_finite_padicInt {p : ℕ} [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Finite G] : IsAddPGroup p G := by
  intro g
  have hcard : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hcast : ((Nat.card G : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  refine ⟨((Nat.card G : ℕ) : ℤ_[p]).valuation, ?_⟩
  have hunit : ((p : ℤ_[p]) ^ ((Nat.card G : ℕ) : ℤ_[p]).valuation) =
      ↑(PadicInt.unitCoeff hcast)⁻¹ * ((Nat.card G : ℕ) : ℤ_[p]) := by
    rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]
    exact PadicInt.unitCoeff_spec hcast
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, hunit, mul_smul, Nat.cast_smul_eq_nsmul,
    card_nsmul_eq_zero', smul_zero]

/-- The cardinality of a finite $\mathbb{Z}_p$-module is a power of $p$, equal to
$p^{v_p(|G|)}$. -/
theorem natCard_eq_pow_factorization_of_finite_padicInt {p : ℕ} [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Finite G] :
    Nat.card G = p ^ (Nat.card G).factorization p := by
  obtain ⟨m, hm⟩ := (isAddPGroup_of_finite_padicInt (p := p) G).exists_card_eq
  rw [hm, Nat.Prime.factorization_pow Fact.out, Finsupp.single_eq_same]

private theorem flagClass_isFinite_iff_rep {R : Type*} [CommRing R] {k : ℕ}
    (x : FlagClass R k) : x.IsFinite ↔ Finite (x.rep.obj (Fin.last k)) := by
  conv_lhs => rw [← toFlagClass_rep x]
  exact FlagClass.isFinite_toFlagClass_iff x.rep

private theorem flagClass_objCard_eq_rep {R : Type*} [CommRing R] {k : ℕ}
    (x : FlagClass R k) (i : Fin (k + 1)) : x.objCard i = Nat.card (x.rep.obj i) := by
  conv_lhs => rw [← toFlagClass_rep x]
  exact FlagClass.objCard_toFlagClass x.rep i

private theorem flagClass_autCard_eq_rep {R : Type*} [CommRing R] {k : ℕ}
    (x : FlagClass R k) : x.autCard = Nat.card (SurjFlagAut x.rep) := by
  conv_lhs => rw [← toFlagClass_rep x]
  exact FlagClass.autCard_toFlagClass x.rep

private theorem flagClass_rank_eq_rep {p : ℕ} [Fact p.Prime] {k : ℕ}
    (x : FlagClass ℤ_[p] k) : x.rank p = padicRank p (x.rep.obj (Fin.last k)) := by
  conv_lhs => rw [← toFlagClass_rep x]
  exact FlagClass.rank_toFlagClass p x.rep

private theorem natCard_ker_mul_of_surjective_addMonoidHom {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (hφ : Function.Surjective φ) :
    Nat.card φ.ker * Nat.card B = Nat.card A := by
  have heq : Nat.card (A ⧸ φ.ker) = Nat.card B :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [← heq, ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]

/-- In a finite surjective flag over $\mathbb{Z}_p$, $|G_j|$ divides $|G_{j+1}|$. -/
theorem FlagClass.objCard_step_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} {x : FlagClass ℤ_[p] k}
    (hfin : x.IsFinite) (j : Fin k) : x.objCard j.castSucc ∣ x.objCard j.succ := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have : Finite (x.rep.obj j.succ) := x.rep.finite_obj_of_finite_last j.succ
  have : Finite (x.rep.obj j.castSucc) := x.rep.finite_obj_of_finite_last j.castSucc
  rw [flagClass_objCard_eq_rep, flagClass_objCard_eq_rep]
  have hle : Nat.card (x.rep.obj j.castSucc) ≤ Nat.card (x.rep.obj j.succ) :=
    Nat.card_le_card_of_surjective (x.rep.map j) (x.rep.surjective j)
  rw [natCard_eq_pow_factorization_of_finite_padicInt (p := p) (x.rep.obj j.castSucc),
    natCard_eq_pow_factorization_of_finite_padicInt (p := p) (x.rep.obj j.succ)] at hle ⊢
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle)

/-- For a finite flag class over $\mathbb{Z}_p$, $p^{n_j(\mathbf{G})} = |G_{j+1}| / |G_j|$. -/
theorem FlagClass.pow_stepExp {p : ℕ} [Fact p.Prime] {k : ℕ} {x : FlagClass ℤ_[p] k}
    (hfin : x.IsFinite) (j : Fin k) :
    p ^ x.stepExp p j = x.objCard j.succ / x.objCard j.castSucc := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have : Finite (x.rep.obj j.succ) := x.rep.finite_obj_of_finite_last j.succ
  have : Finite (x.rep.obj j.castSucc) := x.rep.finite_obj_of_finite_last j.castSucc
  have hs : x.objCard j.succ = p ^ (x.objCard j.succ).factorization p := by
    rw [flagClass_objCard_eq_rep]
    exact natCard_eq_pow_factorization_of_finite_padicInt (x.rep.obj j.succ)
  have hc : x.objCard j.castSucc = p ^ (x.objCard j.castSucc).factorization p := by
    rw [flagClass_objCard_eq_rep]
    exact natCard_eq_pow_factorization_of_finite_padicInt (x.rep.obj j.castSucc)
  have hdvd : x.objCard j.castSucc ∣ x.objCard j.succ := FlagClass.objCard_step_dvd hfin j
  have hle : (x.objCard j.castSucc).factorization p ≤ (x.objCard j.succ).factorization p := by
    rw [hs, hc] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
  have hdiv : x.objCard j.succ / x.objCard j.castSucc =
      p ^ ((x.objCard j.succ).factorization p - (x.objCard j.castSucc).factorization p) := by
    conv_lhs => rw [hs, hc]
    exact Nat.pow_div hle (Fact.out : p.Prime).pos
  rw [FlagClass.stepExp_def, hdiv, Nat.Prime.factorization_pow Fact.out, Finsupp.single_eq_same]

/-- Real-valued ratio identity $|G_{j+1}| / |G_j| = p^{n_j(\mathbf{G})}$ for a finite flag class
over $\mathbb{Z}_p$. -/
theorem FlagClass.objCard_step_ratio {p : ℕ} [Fact p.Prime] {k : ℕ} {x : FlagClass ℤ_[p] k}
    (hfin : x.IsFinite) (j : Fin k) :
    (x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ) = (p : ℝ) ^ x.stepExp p j := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have : Finite (x.rep.obj j.castSucc) := x.rep.finite_obj_of_finite_last j.castSucc
  have hne : (x.objCard j.castSucc : ℝ) ≠ 0 := by
    rw [flagClass_objCard_eq_rep]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Nat.cast_div (FlagClass.objCard_step_dvd hfin j) hne, ← FlagClass.pow_stepExp hfin j,
    Nat.cast_pow]

/-- The product of step factors $\prod_{j=0}^{k-1} p^{n_j(\mathbf{G})}$ telescopes to $|G_k|$. -/
theorem FlagClass.prod_pow_stepExp {p : ℕ} [Fact p.Prime] {k : ℕ} {x : FlagClass ℤ_[p] k}
    (hfin : x.IsFinite) :
    ∏ j : Fin k, p ^ x.stepExp p j = x.objCard (Fin.last k) := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ k),
      (∏ j : Fin m, p ^ x.stepExp p ⟨j.1, lt_of_lt_of_le j.2 hm⟩) =
        x.objCard ⟨m, Nat.lt_succ_of_le hm⟩ by
    simpa [Fin.last] using h k le_rfl
  intro m hm
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hm)]
    let j : Fin k := ⟨m, hm⟩
    change x.objCard j.castSucc * p ^ x.stepExp p j = x.objCard j.succ
    rw [FlagClass.pow_stepExp hfin j, Nat.mul_div_cancel' (FlagClass.objCard_step_dvd hfin j)]

/-- The sum of step exponents $\sum_{j=0}^{k-1} n_j(\mathbf{G})$ equals $v_p(|G_k|)$. -/
theorem FlagClass.sum_stepExp_eq_factorization {p : ℕ} [Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) :
    ∑ j : Fin k, x.stepExp p j = (x.objCard (Fin.last k)).factorization p := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have h1 : p ^ (∑ j : Fin k, x.stepExp p j) = x.objCard (Fin.last k) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact FlagClass.prod_pow_stepExp hfin
  have h2 : x.objCard (Fin.last k) = p ^ (x.objCard (Fin.last k)).factorization p := by
    rw [flagClass_objCard_eq_rep]
    exact natCard_eq_pow_factorization_of_finite_padicInt (x.rep.obj (Fin.last k))
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.trans h2)

/-! ### 2. Nakayama Surjectivity Criterion and Exact Surjection Count -/

/-- The quotient $G / pG$ of a finite $\mathbb{Z}_p$-module has cardinality $p^{r(G)}$. -/
theorem natCard_modPQuot {p : ℕ} [Fact p.Prime] (G : Type*) [AddCommGroup G] [Module ℤ_[p] G]
    [Finite G] : Nat.card (ModPQuot p G) = p ^ padicRank p G := by
  have : Finite (ModPQuot p G) := Finite.of_surjective _ (modPQuotMk_surjective p G)
  have : Module.Finite (ZMod p) (ModPQuot p G) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (ModPQuot p G)
  rw [padicRank_def, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- The $\mathbb{F}_p$-rank $r(G)$ of a finite $\mathbb{Z}_p$-module satisfies
$r(G) \le v_p(|G|)$. -/
theorem padicRank_le_factorization {p : ℕ} [Fact p.Prime] (G : Type*) [AddCommGroup G]
    [Module ℤ_[p] G] [Finite G] : padicRank p G ≤ (Nat.card G).factorization p := by
  have hle : Nat.card (ModPQuot p G) ≤ Nat.card G :=
    Nat.card_le_card_of_surjective (modPQuotMk p G) (modPQuotMk_surjective p G)
  rw [natCard_modPQuot G, natCard_eq_pow_factorization_of_finite_padicInt (p := p) G] at hle
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle

private theorem finite_quot_p_smul_top {p : ℕ} [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Module.Finite ℤ_[p] G] :
    Finite (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := G)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π : (Fin s.card → ℤ_[p]) →ₗ[ℤ_[p]] G :=
    (Pi.basisFun ℤ_[p] (Fin s.card)).constr ℤ_[p] (fun i ↦ (e i : G))
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    intro y hy
    exact ⟨Pi.single (e.symm ⟨y, hy⟩) 1, by simp [π]⟩
  let S : Submodule ℤ_[p] (Fin s.card → ℤ_[p]) := (p : ℤ_[p]) ^ 1 • ⊤
  have : Finite ((Fin s.card → ℤ_[p]) ⧸ S) :=
    Nat.finite_of_card_ne_zero (by
      rw [PadicInt.natCard_quotient_pPow_smul_top]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let q := (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))).comp π
  have hker : S ≤ LinearMap.ker q := by
    intro v hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨u, -, rfl⟩ := hv
    change Submodule.Quotient.mk (π ((p : ℤ_[p]) ^ 1 • u)) = 0
    rw [pow_one, map_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul (π u) (p : ℤ_[p]) (⊤ : Submodule ℤ_[p] G) trivial
  have hsurj : Function.Surjective (Submodule.liftQ S q hker) := fun y ↦ by
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨v, rfl⟩ := hπ g
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  exact Finite.of_surjective _ hsurj

private noncomputable def quotPSmulTopEquivModPQuot (p : ℕ) [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Module.Finite ℤ_[p] G] :
    (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))) ≃ₗ[ℤ_[p]] ModPQuot p G := by
  have hker : (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G) ≤ LinearMap.ker (modPQuotMk p G) := by
    intro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨g, -, rfl⟩ := hx
    rw [LinearMap.mem_ker, map_smul, Nat.cast_smul_eq_nsmul]
    exact p_nsmul_modPQuot p G (modPQuotMk p G g)
  let ψ : (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))) →ₗ[ℤ_[p]] ModPQuot p G :=
    Submodule.liftQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G)) (modPQuotMk p G) hker
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨g, rfl⟩ := modPQuotMk_surjective p G y
    exact ⟨Submodule.Quotient.mk g, rfl⟩
  have : Finite (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))) := finite_quot_p_smul_top G
  have hinj : Function.Injective ψ :=
    (Finite.injective_iff_surjective (f := (ψ : (G ⧸ ((p : ℤ_[p]) • ⊤)) →
      (G ⧸ ((p : ℤ_[p]) • ⊤))))).mpr hsurj
  exact LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩

private theorem quotPSmulTopEquivModPQuot_mk (p : ℕ) [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Module.Finite ℤ_[p] G] (g : G) :
    quotPSmulTopEquivModPQuot p G (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G)) g) =
      modPQuotMk p G g :=
  rfl

/-- **Nakayama surjectivity criterion**: a $\mathbb{Z}_p$-linear map $\mathbb{Z}_p^n \to G$ into
a finitely generated $\mathbb{Z}_p$-module $G$ is surjective if and only if its reduction modulo
$p$ is surjective. -/
theorem surjective_iff_comp_modPQuotMk {p : ℕ} [Fact p.Prime] {n : ℕ} {G : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] [Module.Finite ℤ_[p] G]
    (f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] G) :
    Function.Surjective f ↔ Function.Surjective ((modPQuotMk p G).comp f) := by
  constructor
  · exact fun hf ↦ (modPQuotMk_surjective p G).comp hf
  · intro hsurj
    have hq_surj : Function.Surjective
        ((Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))).comp f) := by
      have hcomp : (quotPSmulTopEquivModPQuot p G).toLinearMap.comp
          ((Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))).comp f) =
          (modPQuotMk p G).comp f := by
        apply LinearMap.ext
        intro v
        exact quotPSmulTopEquivModPQuot_mk p G (f v)
      intro y
      obtain ⟨v, hv⟩ := hsurj (quotPSmulTopEquivModPQuot p G y)
      refine ⟨v, (quotPSmulTopEquivModPQuot p G).injective ?_⟩
      simpa [← hcomp] using hv
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    apply Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal ℤ_[p])
      (Module.finite_def.mp (inferInstance : Module.Finite ℤ_[p] G)) (by
        rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    rw [top_le_iff, sup_comm, PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul,
      ← Submodule.map_mkQ_eq_top, ← LinearMap.range_comp]
    exact LinearMap.range_eq_top_of_surjective _ hq_surj

private theorem padicInt_smul_modPQuot_eq_toZMod {p : ℕ} [Fact p.Prime] {G : Type*}
    [AddCommGroup G] [Module ℤ_[p] G] (c : ℤ_[p]) (y : ModPQuot p G) :
    c • y = (PadicInt.toZMod c) • y := by
  rw [zmod_smul_modPQuot_eq, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  have hdvd : (p : ℤ_[p]) ∣ c - ((PadicInt.toZMod c).val : ℤ_[p]) := by
    rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨d, hd⟩ := hdvd
  have hzero : (c - ((PadicInt.toZMod c).val : ℤ_[p])) • y = 0 := by
    rw [hd, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, p_nsmul_modPQuot, smul_zero]
  rw [sub_smul, sub_eq_zero] at hzero
  exact hzero

private theorem prod_Icc_int_eq_div_of_le {p : ℕ} [hp : Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) :
    (∏ i ∈ Finset.Icc ((n : ℤ) - r + 1) (n : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) =
      ((∏ i : Fin r, (p ^ n - p ^ (i : ℕ)) : ℕ) : ℝ) / ((p ^ (n * r) : ℕ) : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hfac : ∀ k : Fin r, (p ^ n - p ^ (k : ℕ) : ℕ) / (p ^ n : ℝ) =
      1 - (p : ℝ)⁻¹ ^ ((n : ℤ) - k) := fun k ↦ by
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos (le_trans k.isLt.le hrn)), Nat.cast_pow,
      Nat.cast_pow, sub_div, div_self (pow_ne_zero n hp0), inv_zpow', neg_sub, zpow_sub₀ hp0,
      zpow_natCast, zpow_natCast]
  have hbij : ∏ i ∈ Finset.Icc ((n : ℤ) - r + 1) (n : ℤ), (1 - (p : ℝ)⁻¹ ^ i) =
      ∏ k : Fin r, (1 - (p : ℝ)⁻¹ ^ ((n : ℤ) - k)) := by
    refine (Finset.prod_bij (fun (k : Fin r) _ ↦ (n : ℤ) - k)
      (fun k _ ↦ by simp only [Finset.mem_Icc]; omega)
      (fun k₁ _ k₂ _ hk ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_Icc] at hi
    have htoNat : (((n : ℤ) - i).toNat : ℤ) = (n : ℤ) - i := Int.toNat_of_nonneg (by omega)
    exact ⟨⟨((n : ℤ) - i).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  rw [hbij]
  simp_rw [← hfac, Finset.prod_div_distrib]
  congr 1
  · push_cast; rfl
  · push_cast; rw [Finset.prod_const, Finset.card_fin, ← pow_mul]

private theorem natCard_preimage_surjective_addMonoidHom {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (hφ : Function.Surjective φ) (S : Set B) :
    Nat.card {a : A // φ a ∈ S} = Nat.card S * Nat.card φ.ker := by
  let s : B → A := Function.surjInv hφ
  have hs : ∀ b, φ (s b) = b := Function.surjInv_eq hφ
  let e : S × φ.ker ≃ {a : A // φ a ∈ S} :=
    { toFun := fun ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ ↦ ⟨s b + k, by
        rw [map_add, hs b, AddMonoidHom.mem_ker.mp hk, add_zero]; exact hb⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨⟨φ a, ha⟩, ⟨a - s (φ a), by
        rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩⟩
      left_inv := fun ⟨⟨b, hb⟩, ⟨k, hk⟩⟩ ↦ by
        ext
        · change φ (s b + k) = b
          rw [map_add, hs b, AddMonoidHom.mem_ker.mp hk, add_zero]
        · change s b + k - s (φ (s b + k)) = k
          rw [map_add, hs b, AddMonoidHom.mem_ker.mp hk, add_zero, add_sub_cancel_left]
      right_inv := fun ⟨a, ha⟩ ↦ by
        ext
        change s (φ a) + (a - s (φ a)) = a
        abel }
  rw [← Nat.card_congr e, Nat.card_prod]

/-- **Exact surjection count over $\mathbb{Z}_p$** (integer-interval form): for any finite
$\mathbb{Z}_p$-module $G$ and any $n \in \mathbb{N}$,
$|\mathrm{Surj}(\mathbb{Z}_p^n, G)| = |G|^n \prod_{i=n-r(G)+1}^n (1 - p^{-i})$. -/
theorem natCard_surj_padicInt_eq_int {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Finite G] :
    (Nat.card {f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] G // Function.Surjective f} : ℝ) =
      (Nat.card G : ℝ) ^ n *
        ∏ i ∈ Finset.Icc ((n : ℤ) - padicRank p G + 1) (n : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  have : Module.Finite ℤ_[p] G := Module.Finite.of_finite
  have : Finite (ModPQuot p G) := Finite.of_surjective _ (modPQuotMk_surjective p G)
  have : Module.Finite (ZMod p) (ModPQuot p G) := Module.Finite.of_finite
  rw [padicRank_def]
  let r := Module.finrank (ZMod p) (ModPQuot p G)
  let b := Module.finBasis (ZMod p) (ModPQuot p G)
  let red : (Fin n → G) →+ (Fin n → ModPQuot p G) :=
    { toFun := fun v j ↦ modPQuotMk p G (v j)
      map_zero' := by ext j; simp
      map_add' := fun u v ↦ by ext j; simp }
  have hred_surj : Function.Surjective red := fun w ↦ by
    choose g hg using fun j ↦ modPQuotMk_surjective p G (w j)
    exact ⟨g, funext hg⟩
  let toMat : (Fin n → ModPQuot p G) ≃ Matrix (Fin r) (Fin n) (ZMod p) :=
    { toFun := fun w i j ↦ b.equivFun (w j) i
      invFun := fun A j ↦ b.equivFun.symm (A.col j)
      left_inv := fun w ↦ funext fun j ↦ b.equivFun.symm_apply_apply (w j)
      right_inv := fun A ↦ by
        ext i j
        change b.equivFun (b.equivFun.symm (A.col j)) i = A i j
        rw [b.equivFun.apply_symm_apply]
        rfl }
  have hsurj_iff : ∀ v : Fin n → G,
      Function.Surjective ((Pi.basisFun ℤ_[p] (Fin n)).constr ℤ_[p] v) ↔
        Function.Surjective (toMat (red v)).mulVecLin := by
    intro v
    rw [surjective_iff_comp_modPQuotMk]
    have hcomp_eval : ∀ x : Fin n → ℤ_[p],
        b.equivFun (((modPQuotMk p G).comp ((Pi.basisFun ℤ_[p] (Fin n)).constr ℤ_[p] v)) x) =
          (toMat (red v)).mulVecLin (PadicInt.toZMod ∘ x) := by
      intro x
      ext i
      have h1 : ((Pi.basisFun ℤ_[p] (Fin n)).constr ℤ_[p] v) x = ∑ j : Fin n, x j • v j := by
        simp [Pi.basisFun_equivFun]
      rw [LinearMap.comp_apply, h1, map_sum]
      simp_rw [map_smul, padicInt_smul_modPQuot_eq_toZMod]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Function.comp_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change PadicInt.toZMod (x j) * b.equivFun (modPQuotMk p G (v j)) i =
        b.equivFun (modPQuotMk p G (v j)) i * PadicInt.toZMod (x j)
      rw [mul_comm]
    constructor
    · intro h y
      obtain ⟨x, hx⟩ := h (b.equivFun.symm y)
      refine ⟨PadicInt.toZMod ∘ x, ?_⟩
      rw [← hcomp_eval x, hx, b.equivFun.apply_symm_apply]
    · intro h q
      obtain ⟨u, hu⟩ := h (b.equivFun q)
      choose x hx using fun j ↦ ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (u j)
      refine ⟨x, b.equivFun.injective ?_⟩
      rw [hcomp_eval x, show PadicInt.toZMod ∘ x = u from funext hx, hu]
  let S : Set (Fin n → ModPQuot p G) := {w | Function.Surjective (toMat w).mulVecLin}
  let eSurj : {f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] G // Function.Surjective f} ≃
      {v : Fin n → G // red v ∈ S} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨fun j ↦ f (Pi.single j 1), by
        have hEq : (Pi.basisFun ℤ_[p] (Fin n)).constr ℤ_[p] (fun j ↦ f (Pi.single j 1)) = f := by
          apply (Pi.basisFun ℤ_[p] (Fin n)).ext; intro j; simp
        exact (hsurj_iff _).mp (hEq.symm ▸ hf)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨(Pi.basisFun ℤ_[p] (Fin n)).constr ℤ_[p] v, (hsurj_iff v).mpr hv⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| by
        apply (Pi.basisFun ℤ_[p] (Fin n)).ext; intro j; simp
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun j ↦ by simp }
  let eS : S ≃ {A : Matrix (Fin r) (Fin n) (ZMod p) // Function.Surjective A.mulVecLin} :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨toMat w, hw⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨toMat.symm A, by simpa [S] using hA⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (toMat.symm_apply_apply w)
      right_inv := fun ⟨A, _⟩ ↦ Subtype.ext (toMat.apply_symm_apply A) }
  have hcard_S : Nat.card S =
      if r ≤ n then ∏ i : Fin r, (p ^ n - p ^ (i : ℕ)) else 0 := by
    rw [Nat.card_congr eS, Matrix.natCard_surjective_mulVecLin_field (F := ZMod p) r n]
    simp [ZMod.card]
  have hcard_red : Nat.card red.ker * p ^ (n * r) = Nat.card G ^ n := by
    have hmul := natCard_ker_mul_of_surjective_addMonoidHom red hred_surj
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, natCard_modPQuot G, padicRank_def,
      ← pow_mul, mul_comm r n] at hmul
    exact hmul
  have hcard_eq : Nat.card {f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] G // Function.Surjective f} =
      Nat.card S * Nat.card red.ker := by
    rw [Nat.card_congr eSurj, natCard_preimage_surjective_addMonoidHom red hred_surj S]
  rw [hcard_eq, Nat.cast_mul]
  by_cases hrn : r ≤ n
  · have hpr_ne : ((p ^ (n * r) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)
    have hker_real : (Nat.card red.ker : ℝ) = (Nat.card G : ℝ) ^ n / ((p ^ (n * r) : ℕ) : ℝ) := by
      have hreal : (Nat.card red.ker : ℝ) * ((p ^ (n * r) : ℕ) : ℝ) = (Nat.card G : ℝ) ^ n := by
        exact_mod_cast hcard_red
      exact eq_div_of_mul_eq hpr_ne hreal
    rw [hker_real, hcard_S, ite_eq_left_iff.mpr fun h ↦ absurd hrn h,
      prod_Icc_int_eq_div_of_le hrn]
    ring
  · have hlt : n < r := lt_of_not_ge hrn
    have h0 : (0 : ℤ) ∈ Finset.Icc ((n : ℤ) - r + 1) (n : ℤ) := Finset.mem_Icc.mpr (by omega)
    rw [hcard_S, ite_eq_right_iff.mpr fun h ↦ absurd h hrn, Nat.cast_zero, zero_mul,
      Finset.prod_eq_zero h0 (by simp), mul_zero]

/-- **Exact surjection count over $\mathbb{Z}_p$**: for a finite $\mathbb{Z}_p$-module $G$ and
$n \ge r(G)$,
$|\mathrm{Surj}(\mathbb{Z}_p^n, G)| = |G|^n \prod_{i=n-r(G)+1}^n (1 - p^{-i})$. -/
theorem natCard_surj_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ} (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Finite G] (hn : padicRank p G ≤ n) :
    (Nat.card {f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] G // Function.Surjective f} : ℝ) =
      (Nat.card G : ℝ) ^ n *
        ∏ i ∈ Finset.Icc (n - padicRank p G + 1) n, (1 - (p : ℝ)⁻¹ ^ i) := by
  rw [natCard_surj_padicInt_eq_int n G]
  congr 1
  refine (Finset.prod_bij (fun (i : ℕ) _ ↦ (i : ℤ))
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun i₁ _ i₂ _ h ↦ Int.ofNat.inj h)
    (fun z hz ↦ ?_)
    (fun i _ ↦ by rw [zpow_natCast])).symm
  simp only [Finset.mem_Icc] at hz
  exact ⟨z.toNat, Finset.mem_Icc.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩

/-- When $n < r(G)$, there are no surjective $\mathbb{Z}_p$-linear maps
$\mathbb{Z}_p^n \twoheadrightarrow G$. -/
theorem natCard_surj_padicInt_eq_zero_of_lt {p : ℕ} [Fact p.Prime] {n : ℕ} (G : Type*)
    [AddCommGroup G] [Module ℤ_[p] G] [Finite G] (hn : n < padicRank p G) :
    Nat.card {f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] G // Function.Surjective f} = 0 := by
  apply Nat.cast_injective (R := ℝ)
  rw [natCard_surj_padicInt_eq_int n G, Nat.cast_zero]
  have h0 : (0 : ℤ) ∈ Finset.Icc ((n : ℤ) - padicRank p G + 1) (n : ℤ) :=
    Finset.mem_Icc.mpr (by omega)
  rw [Finset.prod_eq_zero h0 (by simp), mul_zero]

/-! ### 3. Lemma 3.1 and Finiteness of Bounded Flag Classes -/

private theorem kerFlag_surjective_onto_equiv {R : Type*} [CommRing R] {n k : ℕ}
    (G : SurjFlag R k) :
    Function.Surjective (fun f : G.Surj n ↦
      (⟨kerFlag G f, ⟨quotFlagKerFlagEquiv G f⟩⟩ :
        {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) G)})) := by
  rintro ⟨F, ⟨e⟩⟩
  let f : G.Surj n :=
    ⟨(e.equiv (Fin.last k)).toLinearMap.comp (F.sub (Fin.last k)).mkQ,
      (e.equiv (Fin.last k)).surjective.comp (Submodule.mkQ_surjective _)⟩
  refine ⟨f, Subtype.ext ?_⟩
  ext i v
  simp only [kerFlag_sub, LinearMap.mem_ker, LinearMap.comp_apply, f]
  change G.toObj i (e.equiv (Fin.last k) (Submodule.Quotient.mk v)) = 0 ↔ v ∈ F.sub i
  rw [← e.comm_toObj i (Submodule.Quotient.mk v),
    map_eq_zero_iff (e.equiv i) (e.equiv i).injective, quotFlag_toObj F i]
  change (Submodule.Quotient.mk v : (Fin n → R) ⧸ F.sub i) = 0 ↔ v ∈ F.sub i
  exact Submodule.Quotient.mk_eq_zero (F.sub i)

/-- The set of $k$-injective flags in $R^n$ with quotient isomorphic to a finite flag $\mathbf{G}$
is finite. -/
theorem finite_injFlag_equiv {R : Type*} [CommRing R] {n k : ℕ} (G : SurjFlag R k)
    [Finite (G.obj (Fin.last k))] :
    Finite {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} := by
  have : Finite ((Fin n → R) →ₗ[R] G.obj (Fin.last k)) := by
    refine Finite.of_injective (fun f j ↦ f (Pi.single j 1)) (fun f₁ f₂ h ↦ ?_)
    apply (Pi.basisFun R (Fin n)).ext
    intro j
    simpa [Pi.basisFun_apply] using congrFun h j
  have : Finite (G.Surj n) := Subtype.finite
  exact Finite.of_surjective _ (kerFlag_surjective_onto_equiv G)

/-- The set of $k$-injective flags in $R^n$ whose quotient flag lies in a finite isomorphism class
$x \in \mathbf{Fl}_k(R)$ is finite. -/
theorem finite_injFlag_toFlagClass_eq {R : Type*} [CommRing R] {n k : ℕ}
    (x : FlagClass R k) (hfin : x.IsFinite) :
    Finite {F : InjFlag R n k // toFlagClass (quotFlag F) = x} := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have : Finite {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) x.rep)} :=
    finite_injFlag_equiv x.rep
  have heqv : {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) x.rep)} ≃
      {F : InjFlag R n k // toFlagClass (quotFlag F) = x} :=
    Equiv.subtypeEquivRight fun F ↦ by
      conv_rhs => rw [← toFlagClass_rep x]
      exact (toFlagClass_eq_iff (quotFlag F) x.rep).symm
  exact Finite.of_equiv _ heqv

/-- Canonical bijection between the orbit space $\mathrm{Surj}(R^n, \mathbf{G}) /
\mathrm{Aut}(\mathbf{G})$ and $\{\mathcal{F} \in \mathcal{F}l_k(R^n) : R^n / \mathcal{F}
\simeq \mathbf{G}\}$ (Section 3, proof of Lemma 3.1). -/
noncomputable def orbitEquivInjFlag {R : Type*} [CommRing R] {n k : ℕ} (G : SurjFlag R k) :
    MulAction.orbitRel.Quotient (SurjFlagAut G) (G.Surj n) ≃
      {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} := by
  let φ : G.Surj n → {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} :=
    fun f ↦ ⟨kerFlag G f, ⟨quotFlagKerFlagEquiv G f⟩⟩
  let qφ : MulAction.orbitRel.Quotient (SurjFlagAut G) (G.Surj n) →
      {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} :=
    Quotient.lift φ fun f₁ f₂ h ↦ by
      obtain ⟨σ, hσ⟩ := h
      exact Subtype.ext (kerFlag_eq_iff_exists_smul.mpr ⟨σ, hσ⟩).symm
  refine Equiv.ofBijective qφ ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h ↦ ?_) hq
    apply Quotient.sound
    obtain ⟨σ, hσ⟩ := kerFlag_eq_iff_exists_smul.mp (congrArg Subtype.val h).symm
    exact ⟨σ, hσ⟩
  · intro x
    obtain ⟨f, rfl⟩ := kerFlag_surjective_onto_equiv G x
    exact ⟨Quotient.mk _ f, rfl⟩

/-- **Orbit-counting identity** (Section 3, Lemma 3.1):
$|\{\mathcal{F} \in \mathcal{F}l_k(R^n) : R^n / \mathcal{F} \simeq \mathbf{G}\}| \cdot
|\mathrm{Aut}(\mathbf{G})| = |\mathrm{Surj}(R^n, \mathbf{G})|$. -/
theorem natCard_injFlag_equiv_mul_aut {R : Type*} [CommRing R] {n k : ℕ} (G : SurjFlag R k) :
    Nat.card {F : InjFlag R n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} *
        Nat.card (SurjFlagAut G) = Nat.card (G.Surj n) := by
  let Q := MulAction.orbitRel.Quotient (SurjFlagAut G) (G.Surj n)
  let e : Q × SurjFlagAut G ≃ G.Surj n :=
    Equiv.ofBijective (fun p : Q × SurjFlagAut G ↦ p.2 • Quotient.out p.1) ⟨?_, ?_⟩
  · rw [← Nat.card_congr (orbitEquivInjFlag G), ← Nat.card_prod, Nat.card_congr e]
  · rintro ⟨q₁, σ₁⟩ ⟨q₂, σ₂⟩ h
    dsimp only at h
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      apply Quotient.sound
      refine ⟨σ₁⁻¹ * σ₂, ?_⟩
      change (σ₁⁻¹ * σ₂) • Quotient.out q₂ = Quotient.out q₁
      rw [mul_smul, ← h, inv_smul_smul]
    subst hq
    have hσ : (σ₂⁻¹ * σ₁) • Quotient.out q₁ = Quotient.out q₁ := by
      rw [mul_smul, h, inv_smul_smul]
    have h1 : σ₂⁻¹ * σ₁ = 1 := surjFlagAut_smul_free hσ
    exact Prod.ext rfl (inv_mul_eq_one.mp h1).symm
  · intro f
    let q : Q := Quotient.mk _ f
    have hrel : MulAction.orbitRel (SurjFlagAut G) (G.Surj n) f (Quotient.out q) :=
      Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨σ, hσ⟩ := hrel
    exact ⟨(q, σ), hσ⟩

/-- **Lemma 3.1** for a concrete finite $k$-surjective flag
$\mathbf{G}$ over $\mathbb{Z}_p$: for $n \ge r(G_k)$, the number of $k$-injective flags
$\mathcal{F}$ in $\mathbb{Z}_p^n$ with $\mathbb{Z}_p^n / \mathcal{F} \simeq \mathbf{G}$ is
$\frac{|G_k|^n}{|\mathrm{Aut}(\mathbf{G})|} \prod_{i=n-r(G_k)+1}^n (1 - p^{-i})$. -/
theorem natCard_injFlag_quotFlag_equiv {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (G : SurjFlag ℤ_[p] k) [Finite (G.obj (Fin.last k))]
    (hn : padicRank p (G.obj (Fin.last k)) ≤ n) :
    (Nat.card {F : InjFlag ℤ_[p] n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} : ℝ) =
      ((Nat.card (G.obj (Fin.last k)) : ℝ) ^ n / (Nat.card (SurjFlagAut G) : ℝ)) *
        ∏ i ∈ Finset.Icc (n - padicRank p (G.obj (Fin.last k)) + 1) n, (1 - (p : ℝ)⁻¹ ^ i) := by
  have : Finite (SurjFlagAut G) := SurjFlagAut.finite_of_finite_last G
  have haut_ne : (Nat.card (SurjFlagAut G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : (Nat.card {F : InjFlag ℤ_[p] n k // Nonempty (SurjFlagEquiv (quotFlag F) G)} : ℝ) *
      (Nat.card (SurjFlagAut G) : ℝ) = (Nat.card (G.Surj n) : ℝ) := by
    exact_mod_cast natCard_injFlag_equiv_mul_aut G
  rw [eq_div_of_mul_eq haut_ne hmul, natCard_surj_padicInt (G.obj (Fin.last k)) hn,
    mul_div_right_comm]

/-- **Lemma 3.1** for a finite flag isomorphism class
$x \in \mathbf{Fl}_k(\mathbb{Z}_p)$: for $n \ge r(x)$, the number of $k$-injective flags
$\mathcal{F}$ in $\mathbb{Z}_p^n$ with $[\mathbb{Z}_p^n / \mathcal{F}] = x$ is
$\frac{|G_k|^n}{|\mathrm{Aut}(x)|} \prod_{i=n-r(x)+1}^n (1 - p^{-i})$. -/
theorem natCard_injFlag_toFlagClass_eq {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (x : FlagClass ℤ_[p] k) (hfin : x.IsFinite) (hn : x.rank p ≤ n) :
    (Nat.card {F : InjFlag ℤ_[p] n k // toFlagClass (quotFlag F) = x} : ℝ) =
      ((x.objCard (Fin.last k) : ℝ) ^ n / (x.autCard : ℝ)) *
        ∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i) := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have heqv : {F : InjFlag ℤ_[p] n k // toFlagClass (quotFlag F) = x} ≃
      {F : InjFlag ℤ_[p] n k // Nonempty (SurjFlagEquiv (quotFlag F) x.rep)} :=
    Equiv.subtypeEquivRight fun F ↦ by
      conv_lhs => rw [← toFlagClass_rep x]
      exact toFlagClass_eq_iff (quotFlag F) x.rep
  rw [Nat.card_congr heqv, flagClass_objCard_eq_rep, flagClass_autCard_eq_rep,
    flagClass_rank_eq_rep]
  exact natCard_injFlag_quotFlag_equiv x.rep (by rwa [← flagClass_rank_eq_rep])

/-- When $n < r(x)$, there are no $k$-injective flags $\mathcal{F}$ in $\mathbb{Z}_p^n$ with
$[\mathbb{Z}_p^n / \mathcal{F}] = x$. -/
theorem natCard_injFlag_toFlagClass_eq_zero_of_lt_rank {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (x : FlagClass ℤ_[p] k) (hfin : x.IsFinite) (hn : n < x.rank p) :
    Nat.card {F : InjFlag ℤ_[p] n k // toFlagClass (quotFlag F) = x} = 0 := by
  have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
  have : Finite (SurjFlagAut x.rep) := SurjFlagAut.finite_of_finite_last x.rep
  have heqv : {F : InjFlag ℤ_[p] n k // toFlagClass (quotFlag F) = x} ≃
      {F : InjFlag ℤ_[p] n k // Nonempty (SurjFlagEquiv (quotFlag F) x.rep)} :=
    Equiv.subtypeEquivRight fun F ↦ by
      conv_lhs => rw [← toFlagClass_rep x]
      exact toFlagClass_eq_iff (quotFlag F) x.rep
  rw [Nat.card_congr heqv]
  have hmul := natCard_injFlag_equiv_mul_aut (n := n) x.rep
  rw [natCard_surj_padicInt_eq_zero_of_lt (x.rep.obj (Fin.last k))
    (by rwa [← flagClass_rank_eq_rep])] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right Nat.card_pos.ne'

/-- There are only finitely many finite $k$-surjective flag classes over $\mathbb{Z}_p$ with a
prescribed tuple of step exponents $e : \mathrm{Fin}\,k \to \mathbb{N}$. -/
theorem finite_flagClass_stepExp_eq {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (e : Fin k → ℕ) :
    Finite {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} := by
  let N := ∑ j : Fin k, e j
  let K : Submodule ℤ_[p] (Fin N → ℤ_[p]) := (p : ℤ_[p]) ^ N • ⊤
  have : Finite ((Fin N → ℤ_[p]) ⧸ K) :=
    Nat.finite_of_card_ne_zero (by
      rw [PadicInt.natCard_quotient_pPow_smul_top]
      exact pow_ne_zero _ hp.out.ne_zero)
  let T := {F : InjFlag ℤ_[p] N k // K ≤ F.sub (Fin.last k)}
  have : Finite T := by
    refine Finite.of_injective
      (fun F : T ↦ fun i : Fin (k + 1) ↦ ((F.1.sub i).map K.mkQ : Set ((Fin N → ℤ_[p]) ⧸ K)))
      (fun F₁ F₂ h ↦ Subtype.ext ?_)
    ext i v
    have hset : ((F₁.1.sub i).map K.mkQ : Set ((Fin N → ℤ_[p]) ⧸ K)) =
        ((F₂.1.sub i).map K.mkQ : Set ((Fin N → ℤ_[p]) ⧸ K)) := congrFun h i
    have hsub : (F₁.1.sub i).map K.mkQ = (F₂.1.sub i).map K.mkQ := SetLike.coe_injective hset
    have hcomap : Submodule.comap K.mkQ ((F₁.1.sub i).map K.mkQ) =
        Submodule.comap K.mkQ ((F₂.1.sub i).map K.mkQ) := congrArg (Submodule.comap K.mkQ) hsub
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
      sup_eq_right.mpr (F₁.2.trans (F₁.1.antitone_sub (Fin.le_last i))),
      sup_eq_right.mpr (F₂.2.trans (F₂.1.antitone_sub (Fin.le_last i)))] at hcomap
    rw [hcomap]
  have hex : ∀ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      ∃ F : T, toFlagClass (quotFlag F.1) = x.1 := by
    rintro ⟨x, hfin, he⟩
    have : Finite (x.rep.obj (Fin.last k)) := (flagClass_isFinite_iff_rep x).mp hfin
    have hsum : (x.objCard (Fin.last k)).factorization p = N := by
      rw [← FlagClass.sum_stepExp_eq_factorization hfin]
      exact Finset.sum_congr rfl fun j _ ↦ he j
    have hcard : Nat.card (x.rep.obj (Fin.last k)) = p ^ N := by
      rw [natCard_eq_pow_factorization_of_finite_padicInt (p := p) (x.rep.obj (Fin.last k)),
        ← flagClass_objCard_eq_rep, hsum]
    have hrank : padicRank p (x.rep.obj (Fin.last k)) ≤ N := by
      calc padicRank p (x.rep.obj (Fin.last k))
          ≤ (Nat.card (x.rep.obj (Fin.last k))).factorization p :=
            padicRank_le_factorization (x.rep.obj (Fin.last k))
        _ = (x.objCard (Fin.last k)).factorization p := by rw [flagClass_objCard_eq_rep]
        _ = N := hsum
    have hsurj_pos : 0 < Nat.card (x.rep.Surj N) := by
      have hreal : (0 : ℝ) < (Nat.card (x.rep.Surj N) : ℝ) := by
        rw [natCard_surj_padicInt (x.rep.obj (Fin.last k)) hrank]
        refine mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) N) (Finset.prod_pos fun i hi ↦ ?_)
        simp only [Finset.mem_Icc] at hi
        have hi1 : 1 ≤ i := by omega
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
        have hlt : (p : ℝ)⁻¹ ^ i < 1 := by
          calc (p : ℝ)⁻¹ ^ i ≤ (p : ℝ)⁻¹ ^ 1 :=
                pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) hi1
            _ = (p : ℝ)⁻¹ := pow_one _
            _ < 1 := inv_lt_one_of_one_lt₀ hp1
        linarith
      exact_mod_cast hreal
    obtain ⟨f⟩ := (Nat.card_pos_iff.mp hsurj_pos).1
    have hK : K ≤ (kerFlag x.rep f).sub (Fin.last k) := by
      intro v hv
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv
      obtain ⟨u, -, rfl⟩ := hv
      simp only [kerFlag_sub, LinearMap.mem_ker, LinearMap.comp_apply, SurjFlag.toObj_last,
        LinearMap.id_apply, map_smul]
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← hcard, card_nsmul_eq_zero']
    refine ⟨⟨kerFlag x.rep f, hK⟩, ?_⟩
    change toFlagClass (quotFlag (kerFlag x.rep f)) = x
    conv_rhs => rw [← toFlagClass_rep x]
    exact (toFlagClass_eq_iff (quotFlag (kerFlag x.rep f)) x.rep).mpr ⟨quotFlagKerFlagEquiv x.rep f⟩
  choose F hF using hex
  exact Finite.of_injective F fun x₁ x₂ h ↦ Subtype.ext (by rw [← hF x₁, ← hF x₂, h])

/-- The set of finite $k$-surjective flag classes over $\mathbb{Z}_p$ is countable. -/
theorem countable_flagClass_isFinite {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Countable {x : FlagClass ℤ_[p] k // x.IsFinite} := by
  have : ∀ e : Fin k → ℕ,
      Countable {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    fun e ↦ have := finite_flagClass_stepExp_eq (p := p) k e; inferInstance
  let ι : {x : FlagClass ℤ_[p] k // x.IsFinite} →
      Σ e : Fin k → ℕ, {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    fun x ↦ ⟨fun j ↦ x.1.stepExp p j, ⟨x.1, x.2, fun _ ↦ rfl⟩⟩
  refine Function.Injective.countable (f := ι) fun x₁ x₂ h ↦ ?_
  exact Subtype.ext (congrArg (fun z ↦ z.2.1) h)

end Papers.arxiv_2403_09909
