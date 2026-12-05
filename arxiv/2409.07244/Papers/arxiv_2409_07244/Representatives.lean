module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cyclic subgroups of GL$(2, q)$",
   arXiv:2409.07244 (v1), https://arxiv.org/abs/2409.07244v1,
   DOI: https://doi.org/10.1080/00927872.2023.2179634.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2409_07244.CyclicAutomorphisms
public import Papers.arxiv_2409_07244.FixedSubgroups

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic

/-!
# Conjugacy Class Representatives, Source Counterexamples, and Repaired Sylow Parameterization

This module formalizes the monomial normalizer dichotomy, Type I / II / III classification,
order-$2$ representatives, genuine-carrier source counterexamples, and sharp repaired Sylow
parameterization for conjugacy classes of reducible cyclic subgroups of $\mathrm{GL}(2, F)$ of
order $m$ under standard Lean axioms.

## Main declarations

* Monomial normalizer: `monomialNormalizer`, `monomialNormalizer_eq_diagonalTorus_or_monomial`,
  `monomialNormalizer_eq_monomial_iff_swapGL`,
  `monomialNormalizer_eq_diagonalTorus_iff_swapGL`,
  `monomialNormalizer_eq_monomial_iff_exists_pow`.
* Classification: `IsTypeISubgroup`, `IsTypeIISubgroup`, `IsTypeIIISubgroup`,
  `isTypeI_or_isTypeII_or_isTypeIII`, `isTypeISubgroup_iff_of_orderOf_eq`,
  `isTypeIISubgroup_iff_of_orderOf_eq`, `exists_isTypeISubgroup`, `exists_isTypeIISubgroup`.
* Order $2$: `not_isTypeIISubgroup_two`, `orderOf_neg_one_units_of_two_dvd`,
  `conj_representatives_order_two`.
* Counterexamples: `counterexample_sylow_subgroup_form_zmod7`,
  `counterexample_typeIII_class_rep_zmod31`.
* Repaired Sylow classification: `repaired_prime_pow_diagCyclicSubgroups_iff`,
  `IsSylowDiagExpPair`, `zpowers_diag_prod_eq_iSup`, `repaired_diagCyclicSubgroups_iff`,
  `repaired_reducibleCyclicConjClasses_representatives`.

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`), Section 3 (`\label{Misc}`,
  lines 375–406).

## Formalization Notes

In `main.tex` (`arXiv:2409.07244v1`), Section 3, lines 385–403,
the Sylow-$p_i$ parameterization $H_i = \langle \mathrm{dia}(\lambda_i, \lambda_i^{k_i}) \rangle$
($0 \le k_i < p_i^{\beta_i}$) omits the $p_i^{\beta_i - 1}$ subgroups
$\langle \mathrm{dia}(\lambda_i^{p_i c_i}, \lambda_i) \rangle$ ($0 \le c_i < p_i^{\beta_i - 1}$).
For $m$ with two or more odd prime factors, this also omits Type III conjugacy classes such as
$[\langle \mathrm{dia}(\lambda^5, \lambda^3) \rangle]$ for $m = 15$ and $q = 31$. Both
genuine-carrier counterexamples and the sharp repaired classification are formalized here.
-/

public section

namespace Papers.arxiv_2409_07244

open scoped Pointwise

/-! ### Monomial normalizer dichotomy -/

private theorem mem_diagCyclic_zpowers {F : Type*} [Field F] {m : ℕ} {d₁ d₂ : Fˣ}
    (hord : Nat.lcm (orderOf d₁) (orderOf d₂) = m) :
    Subgroup.zpowers (TauCeti.diagGL ![d₁, d₂]) ∈ diagCyclicSubgroups F m :=
  mem_diagCyclicSubgroups_iff.mpr
    ⟨Subgroup.zpowers_le.mpr (diagGL_pair_mem_diagonalTorus d₁ d₂),
      inferInstance, by rw [Nat.card_zpowers, orderOf_diagGL_pair, hord]⟩

private theorem diagCyclic_gen {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {H : Subgroup (GL (Fin 2) F)} (hH : H ∈ diagCyclicSubgroups F m) :
    ∃ d₁ d₂ : Fˣ,
      H = Subgroup.zpowers (TauCeti.diagGL ![d₁, d₂]) ∧
        Nat.lcm (orderOf d₁) (orderOf d₂) = m := by
  obtain ⟨hD, hC, hN⟩ := mem_diagCyclicSubgroups_iff.mp hH
  have : Finite H := Nat.finite_of_card_ne_zero (hN ▸ hm.ne')
  obtain ⟨x₀, hx₀⟩ := hC.exists_generator
  have hord : orderOf x₀.1 = m := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hx₀, hN]
  obtain ⟨d₁, d₂, hd⟩ := mem_diagonalTorus_two_iff_exists_diagGL.mp (hD x₀.2)
  refine ⟨d₁, d₂, le_antisymm (fun x hx ↦ let ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hx₀ ⟨x, hx⟩)
    ⟨z, hd ▸ congrArg Subtype.val hz⟩) (Subgroup.zpowers_le.mpr (hd ▸ x₀.2)), ?_⟩
  rw [← orderOf_diagGL_pair, ← hd, hord]

private theorem orderOf_prime_of_pow {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    {u : Fˣ} (hpow : u ^ p = 1) (hne1 : u ≠ 1) : orderOf u = p :=
  ((Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow)).resolve_left
    fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)

/-- The normalizer $N_{M(2, F)}(H) = N_{\mathrm{GL}(2, F)}(H) \cap M(2, F)$ of $H$ inside
$M(2, F)$. -/
def monomialNormalizer {F : Type*} [Field F] (H : Subgroup (GL (Fin 2) F)) :
    Subgroup (GL (Fin 2) F) :=
  Subgroup.normalizer (H : Set (GL (Fin 2) F)) ⊓ monomialSubgroup F

/-- Unfolding characterization of `monomialNormalizer H`. -/
theorem monomialNormalizer_def {F : Type*} [Field F] (H : Subgroup (GL (Fin 2) F)) :
    monomialNormalizer H = Subgroup.normalizer (H : Set (GL (Fin 2) F)) ⊓ monomialSubgroup F := by
  rfl

/-- Elementwise membership characterization of `monomialNormalizer H`. -/
@[simp]
theorem mem_monomialNormalizer_iff {F : Type*} [Field F] {H : Subgroup (GL (Fin 2) F)}
    {g : GL (Fin 2) F} :
    g ∈ monomialNormalizer H ↔ g ∈ monomialSubgroup F ∧ ConjAct.toConjAct g • H = H := by
  rw [monomialNormalizer_def, Subgroup.mem_inf, ← Subgroup.conjAct_pointwise_smul_iff, and_comm]

private theorem conjAct_diag_smul {F : Type*} [Field F] {H : Subgroup (GL (Fin 2) F)}
    (hH : H ≤ TauCeti.diagonalTorus F 2) {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) :
    ConjAct.toConjAct d • H = H := by
  ext x; rw [Subgroup.mem_smul_pointwise_iff_exists]
  have hcomm : ∀ y ∈ H, ConjAct.toConjAct d • y = y := fun y hy ↦ by
    have hdy : d * y = y * d :=
      congrArg Subtype.val
        (IsMulCommutative.is_comm.comm (⟨d, hd⟩ : TauCeti.diagonalTorus F 2) ⟨y, hH hy⟩)
    rw [ConjAct.toConjAct_smul, hdy, mul_inv_cancel_right]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hcomm y hy).symm ▸ hy, fun hx ↦ ⟨x, hx, hcomm x hx⟩⟩

private theorem diagonalTorus_le_monomialNormalizer {F : Type*} [Field F]
    {H : Subgroup (GL (Fin 2) F)} (hH : H ≤ TauCeti.diagonalTorus F 2) :
    TauCeti.diagonalTorus F 2 ≤ monomialNormalizer H := fun _ hd ↦
  mem_monomialNormalizer_iff.mpr
    ⟨diagonalTorus_le_monomialSubgroup F hd, conjAct_diag_smul hH hd⟩

/-- For any $H \le D(2, F)$, `monomialNormalizer H` equals `TauCeti.diagonalTorus F 2` or
`monomialSubgroup F`. -/
theorem monomialNormalizer_eq_diagonalTorus_or_monomial {F : Type*} [Field F]
    {H : Subgroup (GL (Fin 2) F)} (hH : H ≤ TauCeti.diagonalTorus F 2) :
    monomialNormalizer H = TauCeti.diagonalTorus F 2 ∨
      monomialNormalizer H = monomialSubgroup F := by
  have hd := diagonalTorus_le_monomialNormalizer hH
  have hm : monomialNormalizer H ≤ monomialSubgroup F := monomialNormalizer_def H ▸ inf_le_right
  by_cases hswap : swapGL F ∈ monomialNormalizer H
  · refine Or.inr (le_antisymm hm fun g hg ↦ ?_)
    rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp hg with hgd | ⟨d, hdd, rfl⟩
    · exact hd hgd
    · exact (monomialNormalizer H).mul_mem (hd hdd) hswap
  · refine Or.inl (le_antisymm (fun g hg ↦ ?_) hd)
    rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp (hm hg) with hgd | ⟨d, hdd, rfl⟩
    · exact hgd
    · have hk := (monomialNormalizer H).mul_mem ((monomialNormalizer H).inv_mem (hd hdd)) hg
      rw [inv_mul_cancel_left] at hk; exact (hswap hk).elim

/-- For $H \le D(2, F)$, `monomialNormalizer H = monomialSubgroup F` iff `swapGL F` normalizes
$H$. -/
theorem monomialNormalizer_eq_monomial_iff_swapGL {F : Type*} [Field F]
    {H : Subgroup (GL (Fin 2) F)} (hH : H ≤ TauCeti.diagonalTorus F 2) :
    monomialNormalizer H = monomialSubgroup F ↔ ConjAct.toConjAct (swapGL F) • H = H := by
  refine ⟨fun h ↦ (mem_monomialNormalizer_iff.mp (h.symm ▸ swapGL_mem_monomialSubgroup F)).2,
    fun hswap ↦ le_antisymm (monomialNormalizer_def H ▸ inf_le_right) fun g hg ↦ ?_⟩
  have hd := diagonalTorus_le_monomialNormalizer hH
  rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp hg with hgd | ⟨d, hdd, rfl⟩
  · exact hd hgd
  · exact (monomialNormalizer H).mul_mem (hd hdd)
      (mem_monomialNormalizer_iff.mpr ⟨swapGL_mem_monomialSubgroup F, hswap⟩)

/-- For $H \le D(2, F)$, `monomialNormalizer H = TauCeti.diagonalTorus F 2` iff `swapGL F` does
not normalize $H$. -/
theorem monomialNormalizer_eq_diagonalTorus_iff_swapGL {F : Type*} [Field F]
    {H : Subgroup (GL (Fin 2) F)} (hH : H ≤ TauCeti.diagonalTorus F 2) :
    monomialNormalizer H = TauCeti.diagonalTorus F 2 ↔
      ConjAct.toConjAct (swapGL F) • H ≠ H := by
  have hne : TauCeti.diagonalTorus F 2 ≠ monomialSubgroup F := fun h ↦
    not_mem_diagonalTorus_swapGL F (h.symm ▸ swapGL_mem_monomialSubgroup F)
  rw [← not_iff_not, not_ne_iff, ← monomialNormalizer_eq_monomial_iff_swapGL hH]
  rcases monomialNormalizer_eq_diagonalTorus_or_monomial hH with h | h
  · rw [h]; exact ⟨fun h1 ↦ (h1 rfl).elim, fun h1 ↦ (hne h1).elim⟩
  · rw [h]; exact ⟨fun _ ↦ rfl, fun _ ↦ hne.symm⟩

private theorem mulAut_sq_to_nat_sq {m : ℕ} (hm : 0 < m)
    {l : MulAut (Multiplicative (ZMod m))} (hl : l ^ 2 = 1) :
    ((mulAutZModEquivUnits m l : (ZMod m)ˣ) : ZMod m).val < m ∧
      ((mulAutZModEquivUnits m l : (ZMod m)ˣ) : ZMod m).val ^ 2 ≡ 1 [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩; refine ⟨ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one]
  have hv2 : (mulAutZModEquivUnits m l) ^ 2 = 1 := by rw [← map_pow, hl, map_one]
  rw [← Units.val_pow_eq_pow_val, hv2, Units.val_one]

private theorem exists_mulAut_sq_of_nat_sq {m k : ℕ} (hm : 0 < m) (hk_lt : k < m)
    (hk_sq : k ^ 2 ≡ 1 [MOD m]) {F : Type*} [Field F] (u : Fˣ) :
    ∃ l : MulAut (Multiplicative (ZMod m)), l ^ 2 = 1 ∧ powAut u l = u ^ k := by
  have : NeZero m := ⟨hm.ne'⟩
  have hkk : (k : ZMod m) * (k : ZMod m) = 1 := by
    have hc := (ZMod.natCast_eq_natCast_iff (k ^ 2) 1 m).mpr hk_sq
    rwa [Nat.cast_pow, sq, Nat.cast_one] at hc
  let v : (ZMod m)ˣ := Units.mkOfMulEqOne (k : ZMod m) (k : ZMod m) hkk
  have hv_sq : v ^ 2 = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, sq]; exact hkk)
  refine ⟨(mulAutZModEquivUnits m).symm v, (mulAutZModEquivUnits m).injective
    (by rw [map_pow, MulEquiv.apply_symm_apply, hv_sq, map_one]), ?_⟩
  rw [powAut_def, ← coe_mulAutZModEquivUnits_apply, MulEquiv.apply_symm_apply]
  change u ^ (k : ZMod m).val = u ^ k; rw [ZMod.val_natCast_of_lt hk_lt]

/-- Over a finite field $F$, given $u \in F^\times$ of order $m$ and $H \in \hat{\mathcal{Y}}$,
`monomialNormalizer H.1 = monomialSubgroup F` iff $H = \langle \mathrm{dia}(u, u^k) \rangle$ with
$k < m$ and $k^2 \equiv 1 \pmod{m}$. -/
theorem monomialNormalizer_eq_monomial_iff_exists_pow {F : Type*} [Field F] [Finite F] {m : ℕ}
    {u : Fˣ} (hu : orderOf u = m) (H : diagCyclicSubgroups F m) :
    monomialNormalizer H.1 = monomialSubgroup F ↔
      ∃ k < m, k ^ 2 ≡ 1 [MOD m] ∧ H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k]) := by
  have hm_pos : 0 < m := hu ▸ (isOfFinOrder_of_finite u).orderOf_pos
  rw [monomialNormalizer_eq_monomial_iff_swapGL (mem_diagCyclicSubgroups_iff.mp H.2).1]
  have hmem := mem_monomialFixedDiagCyclic_swapGL_iff_of_orderOf_eq hu H
  rw [mem_monomialFixedDiagCyclic_iff] at hmem; rw [hmem]
  constructor
  · rintro ⟨l, hl, hH⟩; obtain ⟨hlt, hsq⟩ := mulAut_sq_to_nat_sq hm_pos hl
    exact ⟨_, hlt, hsq, by rw [hH, powAut_def, ← coe_mulAutZModEquivUnits_apply]⟩
  · rintro ⟨k, hlt, hsq, hH⟩; obtain ⟨l, hl, hp⟩ := exists_mulAut_sq_of_nat_sq hm_pos hlt hsq u
    exact ⟨l, hl, hp.symm ▸ hH⟩

/-! ### Type I, Type II, and Type III classification -/

/-- Type I predicate: $H = \langle \mathrm{dia}(u, u) \rangle$ for some $u \in F^\times$ of
order $m$. -/
def IsTypeISubgroup {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) : Prop :=
  ∃ u : Fˣ, orderOf u = m ∧ H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u])

/-- Unfolding characterization of `IsTypeISubgroup`. -/
theorem isTypeISubgroup_def {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) :
    IsTypeISubgroup H =
      ∃ u : Fˣ, orderOf u = m ∧ H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u]) := by rfl

/-- Type II predicate: `monomialNormalizer H.1 = monomialSubgroup F` and `¬ IsTypeISubgroup H`. -/
def IsTypeIISubgroup {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) : Prop :=
  monomialNormalizer H.1 = monomialSubgroup F ∧ ¬ IsTypeISubgroup H

/-- Unfolding characterization of `IsTypeIISubgroup`. -/
theorem isTypeIISubgroup_def {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) :
    IsTypeIISubgroup H = (monomialNormalizer H.1 = monomialSubgroup F ∧ ¬ IsTypeISubgroup H) := by
  rfl

/-- Type III predicate: `monomialNormalizer H.1 = TauCeti.diagonalTorus F 2`. -/
def IsTypeIIISubgroup {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) : Prop :=
  monomialNormalizer H.1 = TauCeti.diagonalTorus F 2

/-- Unfolding characterization of `IsTypeIIISubgroup`. -/
theorem isTypeIIISubgroup_def {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) :
    IsTypeIIISubgroup H = (monomialNormalizer H.1 = TauCeti.diagonalTorus F 2) := by rfl

/-- Every Type I subgroup has monomial normalizer equal to $M(2, F)$. -/
theorem IsTypeISubgroup.monomialNormalizer_eq_monomial {F : Type*} [Field F] {m : ℕ}
    {H : diagCyclicSubgroups F m} (h : IsTypeISubgroup H) :
    monomialNormalizer H.1 = monomialSubgroup F := by
  rw [monomialNormalizer_eq_monomial_iff_swapGL (mem_diagCyclicSubgroups_iff.mp H.2).1]
  obtain ⟨u, -, hH⟩ := h
  rw [hH, conjAct_smul_zpowers, swapGL_mul_diagGL_pair_mul_swapGL_inv]

/-- Type I and Type II subgroups are disjoint. -/
theorem IsTypeISubgroup.not_isTypeIISubgroup {F : Type*} [Field F] {m : ℕ}
    {H : diagCyclicSubgroups F m} (h : IsTypeISubgroup H) : ¬ IsTypeIISubgroup H :=
  fun hII ↦ hII.2 h

/-- Type I and Type III subgroups are disjoint. -/
theorem IsTypeISubgroup.not_isTypeIIISubgroup {F : Type*} [Field F] {m : ℕ}
    {H : diagCyclicSubgroups F m} (h : IsTypeISubgroup H) : ¬ IsTypeIIISubgroup H := fun hIII ↦
  not_mem_diagonalTorus_swapGL F
    (hIII ▸ h.monomialNormalizer_eq_monomial.symm ▸ swapGL_mem_monomialSubgroup F)

/-- Type II and Type III subgroups are disjoint. -/
theorem IsTypeIISubgroup.not_isTypeIIISubgroup {F : Type*} [Field F] {m : ℕ}
    {H : diagCyclicSubgroups F m} (h : IsTypeIISubgroup H) : ¬ IsTypeIIISubgroup H := fun hIII ↦
  not_mem_diagonalTorus_swapGL F (hIII ▸ h.1.symm ▸ swapGL_mem_monomialSubgroup F)

/-- Exhaustive trichotomy: every $H \in \hat{\mathcal{Y}}$ is of Type I, II, or III. -/
theorem isTypeI_or_isTypeII_or_isTypeIII {F : Type*} [Field F] {m : ℕ}
    (H : diagCyclicSubgroups F m) :
    IsTypeISubgroup H ∨ IsTypeIISubgroup H ∨ IsTypeIIISubgroup H := by
  rcases monomialNormalizer_eq_diagonalTorus_or_monomial
      (mem_diagCyclicSubgroups_iff.mp H.2).1 with hD | hM
  · exact Or.inr (Or.inr hD)
  · exact (Classical.em (IsTypeISubgroup H)).elim Or.inl fun hI ↦ Or.inr (Or.inl ⟨hM, hI⟩)

/-- Fixed-generator characterization of Type I subgroups over a finite field. -/
theorem isTypeISubgroup_iff_of_orderOf_eq {F : Type*} [Field F] [Finite F] {m : ℕ} {u : Fˣ}
    (hu : orderOf u = m) (H : diagCyclicSubgroups F m) :
    IsTypeISubgroup H ↔ H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u]) := by
  refine ⟨fun ⟨u', hu', hH⟩ ↦ ?_, fun hH ↦ ⟨u, hu, hH⟩⟩
  have heq := (zpowers_diag_powAut_eq_iff (l₁ := 1) (l₂ := 1) hu' hu).mpr rfl
  rwa [powAut_one (hu' ▸ pow_orderOf_eq_one u'), powAut_one (hu ▸ pow_orderOf_eq_one u),
    ← hH] at heq

/-- Fixed-generator characterization of Type II subgroups over a finite field. -/
theorem isTypeIISubgroup_iff_of_orderOf_eq {F : Type*} [Field F] [Finite F] {m : ℕ} {u : Fˣ}
    (hu : orderOf u = m) (H : diagCyclicSubgroups F m) :
    IsTypeIISubgroup H ↔
      ∃ k < m, k ^ 2 ≡ 1 [MOD m] ∧ ¬ (k ≡ 1 [MOD m]) ∧
        H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k]) := by
  rw [isTypeIISubgroup_def, monomialNormalizer_eq_monomial_iff_exists_pow hu,
    isTypeISubgroup_iff_of_orderOf_eq hu]
  refine ⟨fun ⟨⟨k, hlt, hsq, hH⟩, hne⟩ ↦ ⟨k, hlt, hsq, fun hk1 ↦ hne ?_, hH⟩,
    fun ⟨k, hlt, hsq, hk1, hH⟩ ↦ ⟨⟨k, hlt, hsq, hH⟩, fun hI ↦ hk1 ?_⟩⟩
  · have hpow : u ^ k = u ^ 1 := by rwa [pow_inj_mod, hu]
    simpa [hpow] using hH
  · obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (hH ▸ hI.symm ▸ Subgroup.mem_zpowers (TauCeti.diagGL ![u, u]))
    rw [diagGL_pair_zpow] at hz; obtain ⟨hz1, hz2⟩ := diagGL_pair_inj.mp hz
    have hpow : u ^ k = u ^ 1 := by
      calc u ^ k = (u ^ z) ^ k := by rw [hz1]
        _ = (u ^ k) ^ z := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        _ = u ^ 1 := by rw [hz2, pow_one]
    have hmod := pow_inj_mod.mp hpow; rwa [hu] at hmod

/-- Given $u \in F^\times$ of order $m$, $\langle \mathrm{dia}(u, u) \rangle$ is of Type I. -/
theorem exists_isTypeISubgroup {F : Type*} [Field F] {m : ℕ} {u : Fˣ} (hu : orderOf u = m) :
    ∃ H : diagCyclicSubgroups F m,
      H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u]) ∧ IsTypeISubgroup H :=
  ⟨⟨Subgroup.zpowers (TauCeti.diagGL ![u, u]),
      mem_diagCyclic_zpowers (by rw [hu, Nat.lcm_self])⟩,
    rfl, ⟨u, hu, rfl⟩⟩

/-- For $m \ge 3$ and $u \in F^\times$ of order $m$, $\langle \mathrm{dia}(u, u^{-1}) \rangle$ is
of Type II. -/
theorem exists_isTypeIISubgroup {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 3 ≤ m) {u : Fˣ}
    (hu : orderOf u = m) :
    ∃ H : diagCyclicSubgroups F m,
      H.1 = Subgroup.zpowers (TauCeti.diagGL ![u, u⁻¹]) ∧ IsTypeIISubgroup H := by
  have hmem := mem_diagCyclic_zpowers (d₁ := u) (d₂ := u⁻¹) (by rw [orderOf_inv, hu, Nat.lcm_self])
  have hu_inv : u ^ (m - 1) = u⁻¹ := mul_eq_one_iff_eq_inv.mp <| by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), ← hu, pow_orderOf_eq_one]
  refine ⟨⟨Subgroup.zpowers (TauCeti.diagGL ![u, u⁻¹]), hmem⟩, rfl,
    (isTypeIISubgroup_iff_of_orderOf_eq hu _).mpr ⟨m - 1, by omega, ?_, ?_, by rw [hu_inv]⟩⟩
  · have hsq : (m - 1) ^ 2 = 1 + (m - 2) * m := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
    rw [Nat.ModEq, hsq, Nat.add_mul_mod_self_right]
  · intro hk1; rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      Nat.mod_eq_of_lt (by omega : 1 < m)] at hk1; omega

/-! ### Order-$2$ conjugacy class representatives -/

/-- Over a finite field $F$, there are no Type II subgroups of order $m = 2$. -/
theorem not_isTypeIISubgroup_two {F : Type*} [Field F] [Finite F]
    (H : diagCyclicSubgroups F 2) : ¬ IsTypeIISubgroup H := by
  obtain ⟨d₁, d₂, -, hord⟩ := diagCyclic_gen (by omega) H.2
  have hex_u : ∃ u : Fˣ, orderOf u = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (hord ▸ Nat.dvd_lcm_left _ _) with h1 | h2
    · rcases (Nat.dvd_prime Nat.prime_two).mp (hord ▸ Nat.dvd_lcm_right _ _) with h1' | h2'
      · rw [h1, h1', Nat.lcm_self] at hord; omega
      · exact ⟨d₂, h2'⟩
    · exact ⟨d₁, h2⟩
  obtain ⟨u, hu⟩ := hex_u; rw [isTypeIISubgroup_iff_of_orderOf_eq hu]
  rintro ⟨k, hlt, hsq, hk1, -⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact absurd hsq (by decide)
  · exact hk1 (Nat.ModEq.refl 1)

/-- Over a finite field $F$ with $2 \mid |F| - 1$, $-1 \in F^\times$ has order $2$. -/
theorem orderOf_neg_one_units_of_two_dvd {F : Type*} [Field F] [Finite F]
    (hm : 2 ∣ Nat.card F - 1) : orderOf (-1 : Fˣ) = 2 := by
  refine orderOf_prime_of_pow Nat.prime_two neg_one_sq fun h1 ↦ ?_
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨k, hk⟩ := hm; have := Nat.card_pos (α := F); have hF : Nat.card F = 2 * k + 1 := by omega
  have htwo : (2 : F) = 0 := by
    have hv : ((-1 : Fˣ) : F) = ((1 : Fˣ) : F) := congrArg Units.val h1
    rw [Units.val_neg, Units.val_one] at hv; linear_combination -hv
  have hcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  rw [hF, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, htwo, zero_mul, zero_add,
    Nat.cast_one] at hcast
  exact one_ne_zero hcast

/-- Over a finite field $F$ with $2 \mid |F| - 1$, $\langle \mathrm{dia}(-1, -1) \rangle$ and
$\langle \mathrm{dia}(-1, 1) \rangle$ are non-conjugate and represent all order-$2$ reducible
cyclic subgroups. -/
theorem conj_representatives_order_two {F : Type*} [Field F] [Finite F]
    (hm : 2 ∣ Nat.card F - 1) :
    (∀ g : GL (Fin 2) F,
        ConjAct.toConjAct g • Subgroup.zpowers (TauCeti.diagGL ![(-1 : Fˣ), (-1 : Fˣ)]) ≠
          Subgroup.zpowers (TauCeti.diagGL ![(-1 : Fˣ), 1])) ∧
      ∀ H ∈ reducibleCyclicSubgroups F 2,
        ∃ g : GL (Fin 2) F,
          ConjAct.toConjAct g • H = Subgroup.zpowers (TauCeti.diagGL ![(-1 : Fˣ), (-1 : Fˣ)]) ∨
            ConjAct.toConjAct g • H = Subgroup.zpowers (TauCeti.diagGL ![(-1 : Fˣ), 1]) := by
  have hu := orderOf_neg_one_units_of_two_dvd hm
  have hne : (-1 : Fˣ) ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hu; omega
  refine ⟨fun g hconj ↦ ?_, fun H hH ↦ ?_⟩
  · have hsc : TauCeti.diagGL ![(-1 : Fˣ), (-1 : Fˣ)] =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := by
      rw [← TauCeti.diagGL_const]
      congr 1
      funext i
      fin_cases i <;> rfl
    have hfix : g * TauCeti.diagGL ![(-1 : Fˣ), (-1 : Fˣ)] * g⁻¹ =
        TauCeti.diagGL ![(-1 : Fˣ), (-1 : Fˣ)] := by
      rw [hsc, ← Matrix.GeneralLinearGroup.scalar_commute (-1 : Fˣ) g, mul_inv_cancel_right]
    rw [conjAct_smul_zpowers, hfix] at hconj
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hconj.symm ▸ Subgroup.mem_zpowers _)
    rw [diagGL_pair_zpow] at hz
    exact hne ((diagGL_pair_inj.mp hz).1.symm.trans (diagGL_pair_inj.mp hz).2)
  · obtain ⟨K, hK_eq⟩ := (diagCyclicMonomialClassesEquiv hm).surjective ⟦⟨H, hH⟩⟧
    induction K using Quotient.inductionOn with | h K₀ => ?_
    rw [diagCyclicMonomialClassesEquiv_mk] at hK_eq; obtain ⟨c, hc⟩ := Quotient.exact hK_eq
    have hc_val : ConjAct.toConjAct (ConjAct.ofConjAct c) • H = K₀.1 := by
      simpa using congrArg Subtype.val (hc : c • ⟨H, hH⟩ = diagToReducibleCyclic K₀)
    obtain ⟨d₁, d₂, hK₀, hord⟩ := diagCyclic_gen (by omega) K₀.2
    have hsq : ∀ d : Fˣ, d ^ 2 = 1 → d = 1 ∨ d = -1 := fun d hd ↦ by
      have hv : d.val ^ 2 = 1 := congrArg Units.val hd
      rcases mul_eq_zero.mp (by linear_combination hv : (d.val - 1) * (d.val + 1) = 0) with h | h
      · exact Or.inl (Units.ext (sub_eq_zero.mp h))
      · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h))
    have hd1 := hsq d₁ (orderOf_dvd_iff_pow_eq_one.mp (hord ▸ Nat.dvd_lcm_left _ _))
    have hd2 := hsq d₂ (orderOf_dvd_iff_pow_eq_one.mp (hord ▸ Nat.dvd_lcm_right _ _))
    rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
    · rw [orderOf_one, Nat.lcm_self] at hord; omega
    · refine ⟨swapGL F * ConjAct.ofConjAct c, Or.inr ?_⟩
      rw [map_mul, mul_smul, hc_val, hK₀, conjAct_smul_zpowers,
        swapGL_mul_diagGL_pair_mul_swapGL_inv]
    · exact ⟨ConjAct.ofConjAct c, Or.inr (hc_val.trans hK₀)⟩
    · exact ⟨ConjAct.ofConjAct c, Or.inl (hc_val.trans hK₀)⟩

/-! ### Genuine-carrier counterexamples to the un-repaired Sylow parameterization -/

section Counterexamples

local instance instFactPrimeSevenRep : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeThirtyOneRep : Fact (Nat.Prime 31) := ⟨by decide⟩

private theorem conj_eq_of_le_diag {F : Type*} [Field F] {H K : Subgroup (GL (Fin 2) F)}
    (hH : H ≤ TauCeti.diagonalTorus F 2) (hK : K ≤ TauCeti.diagonalTorus F 2)
    {g : GL (Fin 2) F} (hconj : ConjAct.toConjAct g • H = K) :
    K = H ∨ K = ConjAct.toConjAct (swapGL F) • H := by
  by_cases h_eq : H = K
  · exact Or.inl h_eq.symm
  · rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp
        (mem_monomialSubgroup_of_conj_eq hH hK h_eq hconj) with hgd | ⟨d, hd, rfl⟩
    · exact Or.inl (hconj.symm.trans (conjAct_diag_smul hH hgd))
    · refine Or.inr (hconj.symm.trans ?_); rw [map_mul, mul_smul]
      exact conjAct_diag_smul (fun x hx ↦ by
        rw [Subgroup.mem_smul_pointwise_iff_exists] at hx; obtain ⟨y, hy, rfl⟩ := hx
        exact conj_mem_diagonalTorus_of_mem_monomialSubgroup
          (swapGL_mem_monomialSubgroup F) (hH hy)) hd

/-- Over $\mathbb{Z}/7\mathbb{Z}$ with $m = 3 \mid 7 - 1$ and $u = 2$ of order $3$,
$\langle \mathrm{dia}(1, u) \rangle \in \hat{\mathcal{Y}}$ is of Type III and differs from
$\langle \mathrm{dia}(u, u^k) \rangle$ for all $k \in \mathbb{N}$. -/
theorem counterexample_sylow_subgroup_form_zmod7 :
    let u : (ZMod 7)ˣ := Units.mk0 2 (by decide)
    3 ∣ Nat.card (ZMod 7) - 1 ∧ orderOf u = 3 ∧
      ∃ hH : Subgroup.zpowers (TauCeti.diagGL ![(1 : (ZMod 7)ˣ), u]) ∈
          diagCyclicSubgroups (ZMod 7) 3,
        IsTypeIIISubgroup ⟨Subgroup.zpowers (TauCeti.diagGL ![(1 : (ZMod 7)ˣ), u]), hH⟩ ∧
          ∀ k : ℕ,
            Subgroup.zpowers (TauCeti.diagGL ![(1 : (ZMod 7)ˣ), u]) ≠
              Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k]) := by
  intro u; have hu : orderOf u = 3 := orderOf_prime_of_pow (by decide) (by decide) (by decide)
  have hH := mem_diagCyclic_zpowers (d₁ := (1 : (ZMod 7)ˣ)) (d₂ := u) (m := 3)
    (by rw [orderOf_one, hu, Nat.lcm_one_left])
  have hnot : ∀ k : ℕ,
      Subgroup.zpowers (TauCeti.diagGL ![(1 : (ZMod 7)ˣ), u]) ≠
        Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k]) := by
    intro k heq; obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (heq.symm ▸ Subgroup.mem_zpowers _)
    rw [diagGL_pair_zpow, one_zpow] at hz
    exact (by decide : (1 : (ZMod 7)ˣ) ≠ u) (diagGL_pair_inj.mp hz).1
  refine ⟨by rw [Nat.card_zmod]; decide, hu, hH, ?_, hnot⟩
  rw [isTypeIIISubgroup_def,
    monomialNormalizer_eq_diagonalTorus_iff_swapGL (mem_diagCyclicSubgroups_iff.mp hH).1,
    conjAct_smul_zpowers, swapGL_mul_diagGL_pair_mul_swapGL_inv]
  exact fun hswap ↦ hnot 0 (by simpa using hswap.symm)

/-- Over $\mathbb{Z}/31\mathbb{Z}$ with $m = 15$, $u = 9$ of order $15$, $u_1 = u^5$ of order $3$,
and $u_2 = u^3$ of order $5$, $H = \langle \mathrm{dia}(u_1, u_2) \rangle$ is of Type III and not
$\mathrm{GL}(2, \mathbb{Z}/31\mathbb{Z})$-conjugate to $\langle \mathrm{dia}(u, u) \rangle$,
$\langle \mathrm{dia}(u, u^k) \rangle$, or
$\langle \mathrm{dia}(u_1 u_2, u_1^{k_1} u_2^{k_2}) \rangle$. -/
theorem counterexample_typeIII_class_rep_zmod31 :
    let u : (ZMod 31)ˣ := Units.mk0 9 (by decide)
    let u₁ : (ZMod 31)ˣ := u ^ 5
    let u₂ : (ZMod 31)ˣ := u ^ 3
    let H : Subgroup (GL (Fin 2) (ZMod 31)) := Subgroup.zpowers (TauCeti.diagGL ![u₁, u₂])
    15 ∣ Nat.card (ZMod 31) - 1 ∧ orderOf u = 15 ∧ orderOf u₁ = 3 ∧ orderOf u₂ = 5 ∧
      H ∈ reducibleCyclicSubgroups (ZMod 31) 15 ∧
      (∃ hH : H ∈ diagCyclicSubgroups (ZMod 31) 15, IsTypeIIISubgroup ⟨H, hH⟩) ∧
      ∀ g : GL (Fin 2) (ZMod 31),
        ConjAct.toConjAct g • H ≠ Subgroup.zpowers (TauCeti.diagGL ![u, u]) ∧
          (∀ k : ℕ, ConjAct.toConjAct g • H ≠ Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k])) ∧
          (∀ k₁ k₂ : ℕ,
            ConjAct.toConjAct g • H ≠
              Subgroup.zpowers (TauCeti.diagGL ![u₁ * u₂, u₁ ^ k₁ * u₂ ^ k₂])) := by
  intro u u₁ u₂ H
  have hu₁ : orderOf u₁ = 3 := orderOf_prime_of_pow (by decide) (by decide) (by decide)
  have hu₂ : orderOf u₂ = 5 := orderOf_prime_of_pow (by decide) (by decide) (by decide)
  have hu : orderOf u = 15 := Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr (by decide : u ^ 15 = 1))
    ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
      (hu₁ ▸ orderOf_pow_dvd 5) (hu₂ ▸ orderOf_pow_dvd 3))
  have hH : H ∈ diagCyclicSubgroups (ZMod 31) 15 :=
    mem_diagCyclic_zpowers (d₁ := u₁) (d₂ := u₂) (m := 15) (by rw [hu₁, hu₂]; decide)
  have hentry : ∀ {v : (ZMod 31)ˣ} {n : ℕ}, v ^ n = 1 →
      ∀ w : (ZMod 31)ˣ,
        ∀ x ∈ Subgroup.zpowers (TauCeti.diagGL ![v, w]), (x.val 0 0) ^ n = 1 := by
    intro v n hvn w x hx; obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [diagGL_pair_zpow, diagGL_pair_val_zero_zero]; exact congrArg Units.val (by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hvn, one_zpow] :
      (v ^ z) ^ n = 1)
  have hH3 : ∀ x ∈ H, (x.val 0 0) ^ 3 = 1 := hentry (by decide : u₁ ^ 3 = 1) u₂
  have hS5 : ∀ x ∈ Subgroup.zpowers (TauCeti.diagGL ![u₂, u₁]), (x.val 0 0) ^ 5 = 1 :=
    hentry (by decide : u₂ ^ 5 = 1) u₁
  have hIII : IsTypeIIISubgroup ⟨H, hH⟩ := by
    rw [isTypeIIISubgroup_def,
      monomialNormalizer_eq_diagonalTorus_iff_swapGL (mem_diagCyclicSubgroups_iff.mp hH).1,
      conjAct_smul_zpowers, swapGL_mul_diagGL_pair_mul_swapGL_inv]
    intro hswap
    have h3 := hH3 (TauCeti.diagGL ![u₂, u₁])
      (by rw [← hswap]; exact Subgroup.mem_zpowers (TauCeti.diagGL ![u₂, u₁]))
    rw [diagGL_pair_val_zero_zero] at h3; exact (by decide : (u₂ : ZMod 31) ^ 3 ≠ 1) h3
  have hnc : ∀ {g : GL (Fin 2) (ZMod 31)} {a b : (ZMod 31)ˣ},
      (a : ZMod 31) ^ 3 ≠ 1 → (a : ZMod 31) ^ 5 ≠ 1 →
        ConjAct.toConjAct g • H ≠ Subgroup.zpowers (TauCeti.diagGL ![a, b]) := by
    intro g a b ha3 ha5 hconj
    rcases conj_eq_of_le_diag (mem_diagCyclicSubgroups_iff.mp hH).1
        (Subgroup.zpowers_le.mpr (diagGL_pair_mem_diagonalTorus a b)) hconj with hEq | hswap
    · have h3 := hH3 (TauCeti.diagGL ![a, b])
        (by rw [← hEq]; exact Subgroup.mem_zpowers (TauCeti.diagGL ![a, b]))
      rw [diagGL_pair_val_zero_zero] at h3; exact ha3 h3
    · rw [conjAct_smul_zpowers, swapGL_mul_diagGL_pair_mul_swapGL_inv] at hswap
      have h5 := hS5 (TauCeti.diagGL ![a, b])
        (by rw [← hswap]; exact Subgroup.mem_zpowers (TauCeti.diagGL ![a, b]))
      rw [diagGL_pair_val_zero_zero] at h5; exact ha5 h5
  have hred : H ∈ reducibleCyclicSubgroups (ZMod 31) 15 := by
    have h := (diagToReducibleCyclic ⟨H, hH⟩).2; rwa [coe_diagToReducibleCyclic] at h
  refine ⟨by rw [Nat.card_zmod]; decide, hu, hu₁, hu₂, hred, ⟨hH, hIII⟩, fun g ↦
    ⟨hnc (by decide) (by decide), fun k ↦ hnc (by decide) (by decide),
      fun k₁ k₂ ↦ hnc (by decide) (by decide)⟩⟩

end Counterexamples

/-! ### Sharp repaired Sylow decomposition and conjugacy class representatives -/

private theorem zpowers_diag_eq_of_fst_ord {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm_pos : 0 < m) {u d₁ d₂ : Fˣ} (hu : orderOf u = m) (hd₁ : orderOf d₁ = m)
    (hd₂ : d₂ ^ m = 1) (hord : orderOf (TauCeti.diagGL ![d₁, d₂]) = m) :
    ∃ k < m,
      Subgroup.zpowers (TauCeti.diagGL ![d₁, d₂]) =
        Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k]) ∧
      ∃ n : ℕ, d₁ ^ n = u ∧ d₂ ^ n = u ^ k := by
  obtain ⟨n, hn⟩ := (orderOf_pos_iff.mp (hd₁ ▸ hm_pos)).mem_powers_iff_mem_zpowers.mpr
    (zpowers_eq_of_orderOf_eq (hu.trans hd₁.symm) ▸ Subgroup.mem_zpowers u)
  change d₁ ^ n = u at hn
  have hd₂_mem : d₂ ^ n ∈ Subgroup.zpowers u := by
    rw [unit_torsion_eq_zpowers hm_pos hu]; change (d₂ ^ n) ^ m = 1
    rw [← pow_mul, mul_comm, pow_mul, hd₂, one_pow]
  obtain ⟨m₀, hm₀⟩ := (orderOf_pos_iff.mp (hu ▸ hm_pos)).mem_powers_iff_mem_zpowers.mpr hd₂_mem
  change u ^ m₀ = d₂ ^ n at hm₀
  have hk_pow : u ^ (m₀ % m) = d₂ ^ n := by rw [← hm₀, pow_inj_mod, hu, Nat.mod_mod]
  have hx_mem :
      TauCeti.diagGL ![u, u ^ (m₀ % m)] ∈ Subgroup.zpowers (TauCeti.diagGL ![d₁, d₂]) := by
    have hpow := (Subgroup.zpowers (TauCeti.diagGL ![d₁, d₂])).pow_mem (Subgroup.mem_zpowers _) n
    rwa [diagGL_pair_pow, hn, ← hk_pow] at hpow
  have hcard : Nat.card (Subgroup.zpowers (TauCeti.diagGL ![d₁, d₂])) ≤
      Nat.card (Subgroup.zpowers (TauCeti.diagGL ![u, u ^ (m₀ % m)])) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hord, orderOf_diagGL_pair, hu]
    exact (Nat.lcm_eq_left (hu ▸ orderOf_pow_dvd (x := u) (m₀ % m))).ge
  exact ⟨m₀ % m, Nat.mod_lt m₀ hm_pos,
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx_mem) hcard).symm, n, hn, hk_pow.symm⟩

/-- Over a finite field $F$, for a prime power $p^b$ ($b \ge 1$) and $u \in F^\times$ of order
$p^b$, the cyclic subgroups of $D(2, F)$ of order $p^b$ are precisely
$\langle \mathrm{dia}(u, u^k) \rangle$ ($k < p^b$) and
$\langle \mathrm{dia}(u^{p c}, u) \rangle$ ($c < p^{b - 1}$). -/
theorem repaired_prime_pow_diagCyclicSubgroups_iff {F : Type*} [Field F] [Finite F] {p b : ℕ}
    (hp : p.Prime) (hb : 1 ≤ b) {u : Fˣ} (hu : orderOf u = p ^ b)
    (K : Subgroup (GL (Fin 2) F)) :
    K ∈ diagCyclicSubgroups F (p ^ b) ↔
      (∃ k < p ^ b, K = Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k])) ∨
        (∃ c < p ^ (b - 1), K = Subgroup.zpowers (TauCeti.diagGL ![u ^ (p * c), u])) := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · have hpb_pos : 0 < p ^ b := pow_pos hp.pos b
    obtain ⟨d₁, d₂, hK_zpow, hord⟩ := diagCyclic_gen hpb_pos hK
    obtain ⟨e₁, he₁, hd₁⟩ := (Nat.dvd_prime_pow hp).mp (hord ▸ Nat.dvd_lcm_left _ _)
    obtain ⟨e₂, he₂, hd₂⟩ := (Nat.dvd_prime_pow hp).mp (hord ▸ Nat.dvd_lcm_right _ _)
    rcases eq_or_lt_of_le he₁ with rfl | he₁_lt
    · obtain ⟨k, hk, hEq, -⟩ := zpowers_diag_eq_of_fst_ord hpb_pos hu hd₁
        (orderOf_dvd_iff_pow_eq_one.mp (hd₂ ▸ Nat.pow_dvd_pow p he₂))
        (by rw [orderOf_diagGL_pair, hord])
      exact Or.inl ⟨k, hk, hK_zpow.trans hEq⟩
    · have he₂_eq : e₂ = b := by
        by_contra hne; have hlcm := Nat.lcm_dvd (Nat.pow_dvd_pow p (by omega : e₁ ≤ b - 1))
          (Nat.pow_dvd_pow p (by omega : e₂ ≤ b - 1))
        rw [← hd₁, ← hd₂, hord] at hlcm
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hlcm; omega
      rw [he₂_eq] at hd₂
      obtain ⟨k, hk, -, n, hn₂, hn₁⟩ := zpowers_diag_eq_of_fst_ord hpb_pos hu hd₂
        (orderOf_dvd_iff_pow_eq_one.mp (hd₁ ▸ Nat.pow_dvd_pow p he₁))
        (by rw [orderOf_diagGL_pair, Nat.lcm_comm, hord])
      have hpb_fac : p ^ b = p * p ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
      have hd₁_sub : d₁ ^ (p ^ (b - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hd₁ ▸ Nat.pow_dvd_pow p (by omega : e₁ ≤ b - 1))
      have hpow_d1 : u ^ (k * p ^ (b - 1)) = 1 := by
        rw [pow_mul, ← hn₁, ← pow_mul, mul_comm, pow_mul, hd₁_sub, one_pow]
      obtain ⟨c, rfl⟩ := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (b - 1))).mp
        (hpb_fac ▸ hu ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow_d1)
      have hx : TauCeti.diagGL ![u ^ (p * c), u] ∈ K := by
        have hp' := K.pow_mem (hK_zpow ▸ Subgroup.mem_zpowers (TauCeti.diagGL ![d₁, d₂])) n
        rwa [diagGL_pair_pow, hn₁, hn₂] at hp'
      have hcard :
          Nat.card K ≤ Nat.card (Subgroup.zpowers (TauCeti.diagGL ![u ^ (p * c), u])) := by
        rw [(mem_diagCyclicSubgroups_iff.mp hK).2.2, Nat.card_zpowers, orderOf_diagGL_pair, hu]
        exact (Nat.lcm_eq_right (hu ▸ orderOf_pow_dvd (p * c))).ge
      exact Or.inr ⟨c, Nat.lt_of_mul_lt_mul_left (hpb_fac ▸ hk),
        (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx) hcard).symm⟩
  · rintro (⟨k, -, rfl⟩ | ⟨c, -, rfl⟩)
    · exact mem_diagCyclic_zpowers (by rw [hu, Nat.lcm_eq_left (hu ▸ orderOf_pow_dvd k)])
    · exact mem_diagCyclic_zpowers (by rw [hu, Nat.lcm_eq_right (hu ▸ orderOf_pow_dvd _)])

/-- Canonical Sylow-$p^\beta$ diagonal exponent pair $(a, b)$: $(1, b)$ with $b < p^\beta$ or
$(p c, 1)$ with $c < p^{\beta - 1}$. -/
def IsSylowDiagExpPair (p β a b : ℕ) : Prop :=
  (a = 1 ∧ b < p ^ β) ∨ (∃ c < p ^ (β - 1), a = p * c ∧ b = 1)

/-- Unfolding characterization of `IsSylowDiagExpPair`. -/
theorem isSylowDiagExpPair_def (p β a b : ℕ) :
    IsSylowDiagExpPair p β a b =
      ((a = 1 ∧ b < p ^ β) ∨ (∃ c < p ^ (β - 1), a = p * c ∧ b = 1)) := by rfl

private theorem prod_diagGL_pair {F ι : Type*} [Field F] (S : Finset ι) (x y : ι → Fˣ) :
    TauCeti.diagGL (∏ i ∈ S, ![x i, y i]) =
      TauCeti.diagGL ![∏ i ∈ S, x i, ∏ i ∈ S, y i] := by
  congr 1
  ext j
  fin_cases j <;> simp [Finset.prod_apply]

private theorem prod_pow_crt {F : Type*} [Field F] {s : ℕ} {q : Fin s → ℕ} {x : Fin s → Fˣ}
    (hx : ∀ i, x i ^ q i = 1) {c : ℕ} (i₀ : Fin s)
    (hc : ∀ i, c ≡ (if i = i₀ then 1 else 0) [MOD q i]) : (∏ i, x i) ^ c = x i₀ := by
  have hi₀ : x i₀ ^ c = x i₀ := by
    have hmod : c ≡ 1 [MOD q i₀] := by simpa using hc i₀
    rcases eq_or_ne (q i₀) 0 with h0 | hne0
    · rw [Nat.ModEq, h0, Nat.mod_zero, Nat.mod_zero] at hmod; rw [hmod, pow_one]
    · rw [← Nat.div_add_mod c (q i₀), pow_add, pow_mul, hx i₀, one_pow, one_mul,
        show c % q i₀ = 1 % q i₀ from hmod]
      rcases eq_or_ne (q i₀) 1 with h1 | hne1
      · have := hx i₀; rw [h1, pow_one] at this; simp [this]
      · rw [Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hne0, hne1⟩), pow_one]
  rw [← Finset.prod_pow (M := Fˣ) (Finset.univ : Finset (Fin s)) c x, ← hi₀]
  refine Finset.prod_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ (h (Finset.mem_univ i₀)).elim)
  have hmod : c ≡ 0 [MOD q i] := by simpa [hi] using hc i
  rw [← Nat.div_add_mod c (q i), pow_add, pow_mul, hx i, one_pow, one_mul,
    show c % q i = 0 from hmod, pow_zero]

private theorem orderOf_pow_div_ppow {G : Type*} [Group G] {s m : ℕ} {p β : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hm_eq : m = ∏ i, p i ^ β i) {g : G} (hg : orderOf g = m)
    (i : Fin s) : orderOf (g ^ (m / p i ^ β i)) = p i ^ β i := by
  have hm0 : m ≠ 0 := hm_eq ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
  have hdvd : p i ^ β i ∣ m := hm_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd0 : m / p i ^ β i ≠ 0 := fun h ↦ hm0 ((Nat.div_mul_cancel hdvd).symm.trans (by simp [h]))
  rw [orderOf_pow' g hd0, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
  exact (Nat.div_eq_iff_eq_mul_left (Nat.pos_of_ne_zero hd0) (Nat.div_dvd_of_dvd hdvd)).mpr
    ((Nat.div_mul_cancel hdvd).symm.trans (mul_comm _ _))

/-- For $m = \prod_i p_i^{\beta_i}$ with distinct primes $p_i$ and $u \in F^\times$ of order $m$,
$\langle \mathrm{dia}(\prod_i u_i^{a_i}, \prod_i u_i^{b_i}) \rangle$ equals
$\bigsqcup_i \langle \mathrm{dia}(u_i^{a_i}, u_i^{b_i}) \rangle$. -/
theorem zpowers_diag_prod_eq_iSup {F : Type*} [Field F] {s m : ℕ} {p β : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hm_eq : m = ∏ i, p i ^ β i)
    {u : Fˣ} (hu : orderOf u = m) (a b : Fin s → ℕ) :
    Subgroup.zpowers
        (TauCeti.diagGL
          ![∏ i, (u ^ (m / p i ^ β i)) ^ a i, ∏ i, (u ^ (m / p i ^ β i)) ^ b i]) =
      ⨆ i, Subgroup.zpowers
        (TauCeti.diagGL ![(u ^ (m / p i ^ β i)) ^ a i, (u ^ (m / p i ^ β i)) ^ b i]) := by
  let q : Fin s → ℕ := fun i ↦ p i ^ β i; let u_i : Fin s → Fˣ := fun i ↦ u ^ (m / q i)
  have hui_pow : ∀ i, u_i i ^ q i = 1 := fun i ↦ by
    rw [← pow_mul, Nat.div_mul_cancel (hm_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)),
      ← hu, pow_orderOf_eq_one]
  refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (iSup_le fun i₀ ↦ Subgroup.zpowers_le.mpr ?_)
  · rw [← prod_diagGL_pair]
    have hmem : ∀ S : Finset (Fin s),
        TauCeti.diagGL (∏ i ∈ S, ![u_i i ^ a i, u_i i ^ b i]) ∈
          ⨆ i, Subgroup.zpowers (TauCeti.diagGL ![u_i i ^ a i, u_i i ^ b i]) := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => simp [map_one]
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, map_mul]
        exact Subgroup.mul_mem _
          (le_iSup (fun j ↦ Subgroup.zpowers (TauCeti.diagGL ![u_i j ^ a j, u_i j ^ b j])) i
            (Subgroup.mem_zpowers _)) ih
    exact hmem Finset.univ
  · classical
    let c := Nat.chineseRemainderOfFinset (fun i ↦ if i = i₀ then 1 else 0) q
      Finset.univ (fun i _ ↦ pow_ne_zero _ (hp i).ne_zero)
      (fun i _ j _ hij ↦ ((Nat.coprime_primes (hp i) (hp j)).mpr (hp_inj.ne hij)).pow _ _)
    have hpow_mem :
        TauCeti.diagGL ![∏ i, u_i i ^ a i, ∏ i, u_i i ^ b i] ^ c.1 =
          TauCeti.diagGL ![u_i i₀ ^ a i₀, u_i i₀ ^ b i₀] := by
      rw [diagGL_pair_pow]; congr 1
      have h1 := prod_pow_crt
        (fun i ↦ by rw [← pow_mul, mul_comm, pow_mul, hui_pow i, one_pow])
        i₀ (fun i ↦ c.2 i (Finset.mem_univ i)) (x := fun i ↦ u_i i ^ a i)
      have h2 := prod_pow_crt
        (fun i ↦ by rw [← pow_mul, mul_comm, pow_mul, hui_pow i, one_pow])
        i₀ (fun i ↦ c.2 i (Finset.mem_univ i)) (x := fun i ↦ u_i i ^ b i)
      rw [h1, h2]
    exact hpow_mem ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c.1

/-- Repaired Sylow-product parameterization of $\hat{\mathcal{Y}}$ for
$m = \prod_i p_i^{\beta_i}$ ($\beta_i \ge 1$): $H \in \mathrm{diagCyclicSubgroups}\, F\, m$ iff
$H = \langle \mathrm{dia}(\prod_i u_i^{a_i}, \prod_i u_i^{b_i}) \rangle$ for Sylow pairs
`(a i, b i)` satisfying `IsSylowDiagExpPair (p i) (β i) (a i) (b i)`. -/
theorem repaired_diagCyclicSubgroups_iff {F : Type*} [Field F] [Finite F] {s m : ℕ}
    {p β : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hβ : ∀ i, 1 ≤ β i) (hm_eq : m = ∏ i, p i ^ β i) {u : Fˣ} (hu : orderOf u = m)
    (H : Subgroup (GL (Fin 2) F)) :
    H ∈ diagCyclicSubgroups F m ↔
      ∃ a b : Fin s → ℕ,
        (∀ i, IsSylowDiagExpPair (p i) (β i) (a i) (b i)) ∧
          H = Subgroup.zpowers
            (TauCeti.diagGL
              ![∏ i, (u ^ (m / p i ^ β i)) ^ a i, ∏ i, (u ^ (m / p i ^ β i)) ^ b i]) := by
  let u_i : Fin s → Fˣ := fun i ↦ u ^ (m / p i ^ β i)
  have hu_i : ∀ i, orderOf (u_i i) = p i ^ β i := orderOf_pow_div_ppow hp hm_eq hu
  have hback : ∀ a b : Fin s → ℕ, (∀ i, IsSylowDiagExpPair (p i) (β i) (a i) (b i)) →
      Subgroup.zpowers (TauCeti.diagGL ![∏ i, u_i i ^ a i, ∏ i, u_i i ^ b i]) ∈
        diagCyclicSubgroups F m := by
    intro a b hab
    let g : Fin s → (Fin 2 → Fˣ) := fun i ↦ ![u_i i ^ a i, u_i i ^ b i]
    have hg_ord : ∀ i, orderOf (g i) = p i ^ β i := fun i ↦ by
      have hKi :
          Subgroup.zpowers (TauCeti.diagGL (g i)) ∈ diagCyclicSubgroups F (p i ^ β i) := by
        rw [repaired_prime_pow_diagCyclicSubgroups_iff (hp i) (hβ i) (hu_i i)]
        rcases hab i with ⟨ha1, hblt⟩ | ⟨c, hclt, ha_eq, hb1⟩
        · exact Or.inl ⟨b i, hblt, by simp [g, ha1]⟩
        · exact Or.inr ⟨c, hclt, by simp [g, ha_eq, hb1]⟩
      rw [← orderOf_injective (TauCeti.diagGL (k := F) (ι := Fin 2)) TauCeti.diagGL_injective
        (g i), ← Nat.card_zpowers, (mem_diagCyclicSubgroups_iff.mp hKi).2.2]
    have hprod_ord : ∀ S : Finset (Fin s), orderOf (∏ i ∈ S, g i) = ∏ i ∈ S, p i ^ β i := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert i₀ S hi₀ ih =>
        rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀]
        have hcop : Nat.Coprime (orderOf (g i₀)) (orderOf (∏ i ∈ S, g i)) := by
          rw [hg_ord i₀, ih]; exact Nat.coprime_prod_right_iff.mpr fun j hj ↦
            ((Nat.coprime_primes (hp i₀) (hp j)).mpr (hp_inj.ne fun h ↦ hi₀ (h ▸ hj))).pow _ _
        rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hg_ord i₀, ih]
    refine mem_diagCyclicSubgroups_iff.mpr
      ⟨Subgroup.zpowers_le.mpr (diagGL_pair_mem_diagonalTorus _ _), inferInstance, ?_⟩
    rw [Nat.card_zpowers, ← prod_diagGL_pair,
      orderOf_injective (TauCeti.diagGL (k := F) (ι := Fin 2)) TauCeti.diagGL_injective,
      hprod_ord Finset.univ, ← hm_eq]
  refine ⟨fun hH ↦ ?_, fun ⟨a, b, hab, hH_eq⟩ ↦ hH_eq ▸ hback a b hab⟩
  obtain ⟨hH_diag, hH_cyc, hH_card⟩ := mem_diagCyclicSubgroups_iff.mp hH
  have hm_pos : 0 < m := hm_eq ▸ Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (β i)
  have hfinH : Finite H := Nat.finite_of_card_ne_zero (hH_card ▸ hm_pos.ne')
  obtain ⟨x₀, hx₀⟩ := hH_cyc.exists_generator
  have hord_x₀ : orderOf x₀.1 = m := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hx₀, hH_card]
  let K : Fin s → Subgroup (GL (Fin 2) F) := fun i ↦ Subgroup.zpowers (x₀.1 ^ (m / p i ^ β i))
  have hK_sylow : ∀ i, ∃ ab : ℕ × ℕ, IsSylowDiagExpPair (p i) (β i) ab.1 ab.2 ∧
      K i = Subgroup.zpowers (TauCeti.diagGL ![u_i i ^ ab.1, u_i i ^ ab.2]) := fun i ↦ by
    have hKi : K i ∈ diagCyclicSubgroups F (p i ^ β i) := mem_diagCyclicSubgroups_iff.mpr
      ⟨Subgroup.zpowers_le.mpr ((TauCeti.diagonalTorus F 2).pow_mem (hH_diag x₀.2) _),
        inferInstance, by
        rw [Nat.card_zpowers, orderOf_pow_div_ppow hp hm_eq hord_x₀ i]⟩
    rcases (repaired_prime_pow_diagCyclicSubgroups_iff (hp i) (hβ i) (hu_i i) (K i)).mp hKi with
      ⟨k, hk, hEq⟩ | ⟨c, hc, hEq⟩
    · exact ⟨(1, k), Or.inl ⟨rfl, hk⟩, by simpa using hEq⟩
    · exact ⟨(p i * c, 1), Or.inr ⟨c, hc, rfl, rfl⟩, by simpa using hEq⟩
  choose ab hab hK_eq using hK_sylow
  let a : Fin s → ℕ := fun i ↦ (ab i).1; let b : Fin s → ℕ := fun i ↦ (ab i).2
  let H' := Subgroup.zpowers (TauCeti.diagGL ![∏ i, u_i i ^ a i, ∏ i, u_i i ^ b i])
  have hH'_le : H' ≤ H := by
    rw [show H' = ⨆ i, Subgroup.zpowers (TauCeti.diagGL ![u_i i ^ a i, u_i i ^ b i]) from
      zpowers_diag_prod_eq_iSup hp hp_inj hm_eq hu a b]
    exact iSup_le fun i ↦ hK_eq i ▸ Subgroup.zpowers_le.mpr (H.pow_mem x₀.2 _)
  have hcard_eq : Nat.card H ≤ Nat.card H' := by
    rw [hH_card, (mem_diagCyclicSubgroups_iff.mp (hback a b hab)).2.2]
  exact ⟨a, b, hab, (Subgroup.eq_of_le_of_card_ge hH'_le hcard_eq).symm⟩

/-- Sharp repaired classification of $\mathrm{GL}(\mathrm{Fin}\,2, F)$-conjugacy class
representatives for reducible cyclic subgroups of order $m = \prod_i p_i^{\beta_i}$
($\beta_i \ge 1$) over a finite field $F$: every $G \in \mathrm{reducibleCyclicSubgroups}\, F\, m$
conjugates to a diagonal cyclic subgroup of Type I, Type II, or repaired Sylow Type III form. -/
theorem repaired_reducibleCyclicConjClasses_representatives {F : Type*} [Field F] [Finite F]
    {s m : ℕ} {p β : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hβ : ∀ i, 1 ≤ β i) (hm_eq : m = ∏ i, p i ^ β i) {u : Fˣ} (hu : orderOf u = m)
    {G : Subgroup (GL (Fin 2) F)} (hG : G ∈ reducibleCyclicSubgroups F m) :
    ∃ H ∈ diagCyclicSubgroups F m,
      (∃ g : GL (Fin 2) F, ConjAct.toConjAct g • G = H) ∧
        (H = Subgroup.zpowers (TauCeti.diagGL ![u, u]) ∨
          (∃ k < m, k ^ 2 ≡ 1 [MOD m] ∧ ¬ (k ≡ 1 [MOD m]) ∧
            H = Subgroup.zpowers (TauCeti.diagGL ![u, u ^ k])) ∨
          (monomialNormalizer H = TauCeti.diagonalTorus F 2 ∧
            ∃ a b : Fin s → ℕ,
              (∀ i, IsSylowDiagExpPair (p i) (β i) (a i) (b i)) ∧
                H = Subgroup.zpowers
                  (TauCeti.diagGL
                    ![∏ i, (u ^ (m / p i ^ β i)) ^ a i,
                      ∏ i, (u ^ (m / p i ^ β i)) ^ b i]))) := by
  have hm_dvd : m ∣ Nat.card F - 1 := by
    classical
    let _ := Fintype.ofFinite F
    have hcu : Nat.card Fˣ = Nat.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
    exact hcu ▸ hu ▸ orderOf_dvd_natCard u
  obtain ⟨qH, hqH⟩ := (diagCyclicMonomialClassesEquiv hm_dvd).surjective ⟦⟨G, hG⟩⟧
  induction qH using Quotient.inductionOn with | h H => ?_
  rw [diagCyclicMonomialClassesEquiv_mk] at hqH; obtain ⟨c, hc⟩ := Quotient.exact hqH
  have hconj : ConjAct.toConjAct (ConjAct.ofConjAct c) • G = H.1 := by
    simpa using congrArg Subtype.val (hc : c • ⟨G, hG⟩ = diagToReducibleCyclic H)
  refine ⟨H.1, H.2, ⟨ConjAct.ofConjAct c, hconj⟩, ?_⟩
  rcases isTypeI_or_isTypeII_or_isTypeIII H with hI | hII | hIII
  · exact Or.inl ((isTypeISubgroup_iff_of_orderOf_eq hu H).mp hI)
  · exact Or.inr (Or.inl ((isTypeIISubgroup_iff_of_orderOf_eq hu H).mp hII))
  · refine Or.inr (Or.inr ⟨hIII, ?_⟩)
    exact (repaired_diagCyclicSubgroups_iff hp hp_inj hβ hm_eq hu H.1).mp H.2

end Papers.arxiv_2409_07244
