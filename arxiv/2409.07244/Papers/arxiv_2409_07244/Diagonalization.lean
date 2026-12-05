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

public import Papers.arxiv_2409_07244.Reducibility

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke

/-!
# Diagonalization, $m$-Torsion Uniqueness, and Monomial Normalizer Rigidity

This module establishes the three foundational structural lemmas from Section 1 of the paper on top
of `TauCeti.diagonalTorus`, `TauCeti.diagGL`, and `TauCeti.permutationGL`:

1. **Diagonalization and divisibility**: any finite reducible subgroup $G \le \mathrm{GL}(2, F)$
   whose order is coprime to $\mathrm{char}(F)$ conjugates into `TauCeti.diagonalTorus F 2`; if $G$
   is also cyclic of order $m$, then $m \mid |F| - 1$.
2. **Existence of reducible cyclic subgroups and uniqueness of $m$-torsion**: for every divisor $m$
   of $|F| - 1$, $\mathrm{GL}(2, F)$ admits a reducible cyclic subgroup of order $m$, and
   `TauCeti.diagonalTorus F 2` contains a unique subgroup
   $U \cong (\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/m\mathbb{Z})$ containing every cyclic
   subgroup of `TauCeti.diagonalTorus F 2` of order $m$.
3. **Monomial conjugation rigidity**: if $H_1, H_2 \le \mathrm{TauCeti.diagonalTorus}\, F\, 2$
   are distinct diagonal subgroups and $g H_1 g^{-1} = H_2$ for some $g \in \mathrm{GL}(2, F)$, then
   $g \in M(2, F)$, proved directly via `TauCeti.exists_eq_diagGL_mul_permutationGL_of_forall_ne`.

## Main declarations

* `Papers.arxiv_2409_07244.exists_conj_le_diagonalTorus_of_reducible`: conjugation of
  coprime-order reducible subgroups into `TauCeti.diagonalTorus F 2`.
* `Papers.arxiv_2409_07244.dvd_card_sub_one_of_reducible_isCyclic`: divisibility $m \mid |F| - 1$
  for coprime-order reducible cyclic subgroups of order $m$.
* `Papers.arxiv_2409_07244.exists_unit_orderOf_eq`: existence of a unit $\lambda \in F^\times$ of
  order $m$ when $m \mid |F| - 1$.
* `Papers.arxiv_2409_07244.nonempty_mulEquiv_multiplicative_zmod_iff`: characterization of
  $G \cong \mathbb{Z}/m\mathbb{Z}$ via `IsCyclic G ∧ Nat.card G = m` for $m > 0$.
* `Papers.arxiv_2409_07244.exists_reducible_isCyclic_subgroup`: existence of reducible cyclic
  subgroups of order $m \mid |F| - 1$.
* `Papers.arxiv_2409_07244.diagonalTorsionSubgroup`,
  `Papers.arxiv_2409_07244.existsUnique_diagonal_torsion_subgroup`,
  `Papers.arxiv_2409_07244.existsUnique_ambient_diagonal_torsion_subgroup`: uniqueness of the
  $(\mathbb{Z}/m\mathbb{Z})^2$ torsion subgroup of `TauCeti.diagonalTorus F 2`.
* `Papers.arxiv_2409_07244.mem_monomialSubgroup_of_conj_eq`: monomial membership of any
  $g \in \mathrm{GL}(2, F)$ conjugating one diagonal subgroup to a distinct diagonal subgroup.

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`), `\label{com_red_subgrp}`
  (lines 231–234): `exists_conj_le_diagonalTorus_of_card_ne_zero`,
  `exists_conj_le_diagonalTorus_of_reducible`, `dvd_card_sub_one_of_reducible_isCyclic`.
* `main.tex` (`arXiv:2409.07244v1`), `\label{red_cylc_subgrps}`
  (lines 239–242): `exists_reducible_isCyclic_subgroup`, `existsUnique_diagonal_torsion_subgroup`,
  `existsUnique_ambient_diagonal_torsion_subgroup`.
* `main.tex` (`arXiv:2409.07244v1`), `\label{sbgrps_of_mono_matx}`
  (lines 244–253): `mem_monomialSubgroup_of_conj_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_07244

open Matrix
open scoped Pointwise Polynomial

/-- For any positive integer $m$, a group $G$ is multiplicatively isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$ iff $G$ is cyclic of cardinality $m$. -/
theorem nonempty_mulEquiv_multiplicative_zmod_iff {G : Type*} [Group G] {m : ℕ} (hm : 0 < m) :
    Nonempty (G ≃* Multiplicative (ZMod m)) ↔ IsCyclic G ∧ Nat.card G = m := by
  have hm_ne : NeZero m := ⟨hm.ne'⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    have hcyc_zmod : IsCyclic (Multiplicative (ZMod m)) := inferInstance
    refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rintro ⟨hcyc, hcard⟩
    have hfin : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hm.ne')
    exact ⟨(hcard ▸ zmodCyclicMulEquiv hcyc).symm⟩

/-- Over any field $F$, a finite reducible subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ whose
order is nonzero in $F$ conjugates into `TauCeti.diagonalTorus F 2`. -/
theorem exists_conj_le_diagonalTorus_of_card_ne_zero {F : Type*} [Field F]
    {G : Subgroup (GL (Fin 2) F)} [Finite G] (hcard : (Nat.card G : F) ≠ 0)
    (hred : IsReducibleSubgroup G) :
    ∃ g : GL (Fin 2) F, ConjAct.toConjAct g • G ≤ TauCeti.diagonalTorus F 2 := by
  have hne : NeZero (Nat.card G : F) := ⟨hcard⟩
  rw [isReducibleSubgroup_iff_exists_finrank_one] at hred
  obtain ⟨W₁, hrank₁, hW₁_inv⟩ := hred
  let σ₁ : Subrepresentation (naturalRep G) :=
    { toSubmodule := W₁
      apply_mem_toSubmodule := fun g _ hv ↦ by
        rw [naturalRep_apply]
        exact hW₁_inv g.1 g.2 _ hv }
  obtain ⟨σ₂, hcompl_rep⟩ := exists_isCompl σ₁
  let W₂ : Submodule F (Fin 2 → F) := σ₂.toSubmodule
  have hcompl : IsCompl W₁ W₂ := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hcompl_rep.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hcompl_rep.sup_eq_top
  have hrank_sum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [Module.finrank_fin_fun] at hrank_sum
  have hrank₂ : Module.finrank F W₂ = 1 := by omega
  obtain ⟨⟨v₁, hv₁_mem⟩, hv₁_ne, hv₁_span⟩ := finrank_eq_one_iff'.mp hrank₁
  obtain ⟨⟨v₂, hv₂_mem⟩, hv₂_ne, hv₂_span⟩ := finrank_eq_one_iff'.mp hrank₂
  have hv₁_ne0 : v₁ ≠ 0 := fun h ↦ hv₁_ne (Subtype.ext h)
  have hv₂_ne0 : v₂ ≠ 0 := fun h ↦ hv₂_ne (Subtype.ext h)
  let P : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  have hP_vec : ∀ c₁ c₂ : F, P.mulVec ![c₁, c₂] = c₁ • v₁ + c₂ • v₂ := by
    intro c₁ c₂
    ext i
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    have hu_eq : u = ![u 0, u 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hu_eq, hP_vec] at hu
    have hmem_inf : u 0 • v₁ ∈ W₁ ⊓ W₂ := by
      refine ⟨W₁.smul_mem (u 0) hv₁_mem, ?_⟩
      have hneg : u 0 • v₁ = -(u 1 • v₂) := eq_neg_of_add_eq_zero_left hu
      rw [hneg]
      exact W₂.neg_mem (W₂.smul_mem (u 1) hv₂_mem)
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hu0 : u 0 = 0 := (smul_eq_zero.mp hmem_inf).resolve_right hv₁_ne0
    rw [hu0, zero_smul, zero_add] at hu
    have hu1 : u 1 = 0 := (smul_eq_zero.mp hu).resolve_right hv₂_ne0
    rw [hu_eq, hu0, hu1]
    ext i
    fin_cases i <;> rfl
  have hdetP : P.det ≠ 0 := by
    intro hdet0
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hu_ne (hP_inj (hu0.trans P.mulVecLin.map_zero.symm))
  let p : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero P hdetP
  have hp_val : p.val = P := rfl
  refine ⟨p⁻¹, fun k hk ↦ ?_⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hk
  obtain ⟨h, hhG, rfl⟩ := hk
  change (p⁻¹ * h * p⁻¹⁻¹) ∈ TauCeti.diagonalTorus F 2
  rw [inv_inv, TauCeti.mem_diagonalTorus_iff]
  obtain ⟨c₁, hc₁⟩ := hv₁_span ⟨h.val.mulVec v₁, hW₁_inv h hhG v₁ hv₁_mem⟩
  have hv₂_img : h.val.mulVec v₂ ∈ W₂ := by
    simpa [W₂] using σ₂.apply_mem_toSubmodule ⟨h, hhG⟩ hv₂_mem
  obtain ⟨c₂, hc₂⟩ := hv₂_span ⟨h.val.mulVec v₂, hv₂_img⟩
  have heig₁ : h.val.mulVec v₁ = c₁ • v₁ := congrArg Subtype.val hc₁.symm
  have heig₂ : h.val.mulVec v₂ = c₂ • v₂ := congrArg Subtype.val hc₂.symm
  have hcol₀ : (p⁻¹ * h * p).val.mulVec ![1, 0] = ![c₁, 0] := by
    have hstep : (h * p).val.mulVec ![1, 0] = p.val.mulVec ![c₁, 0] := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hp_val, hP_vec 1 0, one_smul, zero_smul,
        add_zero, heig₁, hP_vec c₁ 0, zero_smul, add_zero]
    calc
      (p⁻¹ * h * p).val.mulVec ![1, 0] = p⁻¹.val.mulVec ((h * p).val.mulVec ![1, 0]) := by
        simp [Matrix.mulVec_mulVec, mul_assoc]
      _ = p⁻¹.val.mulVec (p.val.mulVec ![c₁, 0]) := by rw [hstep]
      _ = (p⁻¹ * p).val.mulVec ![c₁, 0] := by simp [Matrix.mulVec_mulVec]
      _ = ![c₁, 0] := by simp
  have hcol₁ : (p⁻¹ * h * p).val.mulVec ![0, 1] = ![0, c₂] := by
    have hstep : (h * p).val.mulVec ![0, 1] = p.val.mulVec ![0, c₂] := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hp_val, hP_vec 0 1, zero_smul, one_smul,
        zero_add, heig₂, hP_vec 0 c₂, zero_smul, zero_add]
    calc
      (p⁻¹ * h * p).val.mulVec ![0, 1] = p⁻¹.val.mulVec ((h * p).val.mulVec ![0, 1]) := by
        simp [Matrix.mulVec_mulVec, mul_assoc]
      _ = p⁻¹.val.mulVec (p.val.mulVec ![0, c₂]) := by rw [hstep]
      _ = (p⁻¹ * p).val.mulVec ![0, c₂] := by simp [Matrix.mulVec_mulVec]
      _ = ![0, c₂] := by simp
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h01 := congrFun hcol₁ 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h01
  · have h10 := congrFun hcol₀ 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h10
  · exact absurd rfl hij

/-- Over a finite field $F$ of characteristic $p$, any reducible subgroup
$G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ with $p \nmid |G|$ conjugates into
`TauCeti.diagonalTorus F 2`. -/
theorem exists_conj_le_diagonalTorus_of_reducible {F : Type*} [Field F] [Finite F]
    {p : ℕ} [CharP F p] {G : Subgroup (GL (Fin 2) F)} (hpG : ¬ p ∣ Nat.card G)
    (hred : IsReducibleSubgroup G) :
    ∃ g : GL (Fin 2) F, ConjAct.toConjAct g • G ≤ TauCeti.diagonalTorus F 2 := by
  have hcard : (Nat.card G : F) ≠ 0 := by
    rwa [ne_eq, CharP.cast_eq_zero_iff F p]
  exact exists_conj_le_diagonalTorus_of_card_ne_zero hcard hred

/-- Over a finite field $F$ of characteristic $p$, if $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ is a
reducible cyclic subgroup of order $m$ with $p \nmid |G|$, then $m \mid |F| - 1$. -/
theorem dvd_card_sub_one_of_reducible_isCyclic {F : Type*} [Field F] [Finite F]
    {p m : ℕ} [CharP F p] {G : Subgroup (GL (Fin 2) F)} (hpG : ¬ p ∣ Nat.card G)
    (hred : IsReducibleSubgroup G) (hcyc : IsCyclic G) (hcard : Nat.card G = m) :
    m ∣ Nat.card F - 1 := by
  classical
  cases nonempty_fintype F
  obtain ⟨g, hg_diag⟩ := exists_conj_le_diagonalTorus_of_reducible hpG hred
  let e := Subgroup.equivSMul (ConjAct.toConjAct g) G
  obtain ⟨x, hx_gen⟩ := hcyc.exists_generator
  have hord_x : orderOf x = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx_gen, hcard]
  have hord_ex : orderOf (e x).1 = m := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq e x, hord_x]
  obtain ⟨d₁, d₂, hd_eq⟩ :=
    mem_diagonalTorus_two_iff_exists_diagGL.mp (hg_diag (e x).2)
  rw [hd_eq, orderOf_diagGL_pair] at hord_ex
  have hcard_units : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← hord_ex, ← hcard_units]
  exact Nat.lcm_dvd (orderOf_dvd_natCard d₁) (orderOf_dvd_natCard d₂)

/-- Over a finite field $F$, for every divisor $m$ of $|F| - 1$ there exists a unit
$\lambda \in F^\times$ of multiplicative order $m$. -/
theorem exists_unit_orderOf_eq {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) : ∃ u : Fˣ, orderOf u = m := by
  classical
  cases nonempty_fintype F
  obtain ⟨ζ, hζ_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_ζ : orderOf ζ = Nat.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ_gen, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨k, hk⟩ := hm
  refine ⟨ζ ^ k, ?_⟩
  by_cases hk0 : k = 0
  · exfalso
    rw [hk0, mul_zero] at hk
    have hgt : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    omega
  · rw [orderOf_pow' ζ hk0, hord_ζ, hk, mul_comm m k, Nat.gcd_mul_right_left,
      Nat.mul_div_right _ (Nat.pos_of_ne_zero hk0)]

/-- Over a finite field $F$, for every $m$ dividing $|F| - 1$ there exists a reducible cyclic
subgroup $H \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ of order $m$. -/
theorem exists_reducible_isCyclic_subgroup {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    ∃ H : Subgroup (GL (Fin 2) F), IsReducibleSubgroup H ∧ IsCyclic H ∧ Nat.card H = m := by
  obtain ⟨u, hu_ord⟩ := exists_unit_orderOf_eq hm
  let H : Subgroup (GL (Fin 2) F) := Subgroup.zpowers (TauCeti.diagGL ![u, 1])
  have hH_diag : H ≤ TauCeti.diagonalTorus F 2 :=
    Subgroup.zpowers_le.mpr (diagGL_pair_mem_diagonalTorus u 1)
  refine ⟨H, isReducibleSubgroup_of_le_diagonalTorus hH_diag, inferInstance, ?_⟩
  rw [Nat.card_zpowers, orderOf_diagGL_pair, hu_ord, orderOf_one, Nat.lcm_one_right]

/-- The $m$-torsion subgroup $\{d \in D(2, F) \mid d^m = 1\}$ of `TauCeti.diagonalTorus F 2`. -/
def diagonalTorsionSubgroup (F : Type*) [Field F] (m : ℕ) :
    Subgroup (TauCeti.diagonalTorus F 2) where
  carrier := {d : TauCeti.diagonalTorus F 2 | d ^ m = 1}
  one_mem' := one_pow m
  mul_mem' {a b} ha hb := by
    change (a * b) ^ m = 1
    have hcomm : Commute a b := IsMulCommutative.is_comm.comm a b
    rw [hcomm.mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change a⁻¹ ^ m = 1
    rw [inv_pow, ha, inv_one]

@[simp]
theorem mem_diagonalTorsionSubgroup_iff {F : Type*} [Field F] {m : ℕ}
    {d : TauCeti.diagonalTorus F 2} :
    d ∈ diagonalTorsionSubgroup F m ↔ d ^ m = 1 := by
  rfl

/-- Over a finite field $F$, if $u \in F^\times$ has multiplicative order $m > 0$, then
$\langle u \rangle$ coincides with the full $m$-torsion subgroup of $F^\times$. -/
theorem unit_torsion_eq_zpowers {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm_pos : 0 < m) {u : Fˣ} (hu_ord : orderOf u = m) :
    Subgroup.zpowers u = (powMonoidHom m : Fˣ →* Fˣ).ker := by
  classical
  cases nonempty_fintype F
  let T : Subgroup Fˣ := (powMonoidHom m : Fˣ →* Fˣ).ker
  have hle : Subgroup.zpowers u ≤ T := by
    rw [Subgroup.zpowers_le]
    change u ^ m = 1
    rw [← hu_ord, pow_orderOf_eq_one]
  have hpoly_ne : (Polynomial.X ^ m - 1 : F[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_pow_sub_C_ne_zero hm_pos 1
  let S : Finset F := (Polynomial.X ^ m - 1 : F[X]).roots.toFinset
  let emb : T ↪ S :=
    { toFun := fun t ↦ ⟨t.1.val, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          sub_eq_zero]
        have ht : t.1 ^ m = 1 := t.2
        exact congrArg Units.val ht⟩
      inj' := fun t₁ t₂ ht ↦ Subtype.ext (Units.ext (congrArg Subtype.val ht)) }
  have hcard_T : Nat.card T ≤ m :=
    calc
      Nat.card T ≤ Nat.card S := Nat.card_le_card_of_injective emb emb.injective
      _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Multiset.card (Polynomial.X ^ m - 1 : F[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ m - 1 : F[X]).natDegree := Polynomial.card_roots' _
      _ = m := by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hcard_z : Nat.card (Subgroup.zpowers u) = m := by rw [Nat.card_zpowers, hu_ord]
  exact Subgroup.eq_of_le_of_card_ge hle (hcard_T.trans hcard_z.symm.le)

/-- Over a finite field $F$, any two units $u_1, u_2 \in F^\times$ of the same multiplicative order
generate the same cyclic subgroup of $F^\times$. -/
theorem zpowers_eq_of_orderOf_eq {F : Type*} [Field F] [Finite F] {u₁ u₂ : Fˣ}
    (hord : orderOf u₁ = orderOf u₂) :
    Subgroup.zpowers u₁ = Subgroup.zpowers u₂ := by
  have hm_pos : 0 < orderOf u₁ := orderOf_pos u₁
  rw [unit_torsion_eq_zpowers hm_pos rfl, unit_torsion_eq_zpowers hm_pos hord.symm]

/-- Explicit multiplicative isomorphism between `diagonalTorsionSubgroup F m` and
`Multiplicative (ZMod m × ZMod m)` induced by a unit $u \in F^\times$ of order $m > 0$. -/
noncomputable def diagonalTorsionMulEquiv {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm_pos : 0 < m) {u : Fˣ} (hu_ord : orderOf u = m) :
    diagonalTorsionSubgroup F m ≃* Multiplicative (ZMod m × ZMod m) := by
  have hm_ne : NeZero m := ⟨hm_pos.ne'⟩
  have hu_pow_m : u ^ m = 1 := hu_ord ▸ pow_orderOf_eq_one u
  have hT_eq : Subgroup.zpowers u = (powMonoidHom m : Fˣ →* Fˣ).ker :=
    unit_torsion_eq_zpowers hm_pos hu_ord
  let φHom : Multiplicative (ZMod m) →* Subgroup.zpowers u :=
    { toFun := fun a ↦
        ⟨u ^ ZMod.val (Multiplicative.toAdd a),
          (Subgroup.zpowers u).pow_mem (Subgroup.mem_zpowers u) _⟩
      map_one' := by
        ext : 1
        change u ^ ZMod.val (0 : ZMod m) = 1
        simp
      map_mul' := fun a b ↦ by
        ext : 1
        change u ^ ZMod.val (Multiplicative.toAdd a + Multiplicative.toAdd b) =
          u ^ ZMod.val (Multiplicative.toAdd a) * u ^ ZMod.val (Multiplicative.toAdd b)
        rw [ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod
          (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) m
        conv_rhs => rw [← hmod, pow_add, pow_mul, hu_pow_m, one_pow, one_mul] }
  have hφ_bij : Function.Bijective φHom := by
    classical
    cases nonempty_fintype F
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · have hpow : u ^ ZMod.val (Multiplicative.toAdd a) =
          u ^ ZMod.val (Multiplicative.toAdd b) := congrArg Subtype.val hab
      rw [pow_inj_mod, hu_ord, Nat.mod_eq_of_lt (ZMod.val_lt _),
        Nat.mod_eq_of_lt (ZMod.val_lt _)] at hpow
      exact Multiplicative.toAdd.injective (ZMod.val_injective m hpow)
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zpowers, hu_ord]
  let φ : Multiplicative (ZMod m) ≃* Subgroup.zpowers u := MulEquiv.ofBijective φHom hφ_bij
  let mulProdEquiv :
      Multiplicative (ZMod m) × Multiplicative (ZMod m) ≃*
        Multiplicative (ZMod m × ZMod m) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      invFun := fun x ↦
        (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
         Multiplicative.ofAdd (Multiplicative.toAdd x).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hmem_pow : ∀ x ∈ Subgroup.zpowers u, x ^ m = 1 := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hu_pow_m,
      _root_.one_zpow]
  let eTU : Subgroup.zpowers u × Subgroup.zpowers u ≃* diagonalTorsionSubgroup F m :=
    { toFun := fun p ↦ ⟨TauCeti.diagonalTorusEquiv F 2 ![p.1.1, p.2.1], by
        rw [mem_diagonalTorsionSubgroup_iff, ← map_pow]
        have hpow : (![p.1.1, p.2.1] : Fin 2 → Fˣ) ^ m = 1 := by
          funext i
          fin_cases i
          · exact hmem_pow p.1.1 p.1.2
          · exact hmem_pow p.2.1 p.2.2
        rw [hpow, map_one]⟩
      invFun := fun d ↦
        have hd_mem : ∀ i : Fin 2,
            ((TauCeti.diagonalTorusEquiv F 2).symm d.1) i ∈ Subgroup.zpowers u := fun i ↦ by
          have hd_pow : d.1 ^ m = 1 := mem_diagonalTorsionSubgroup_iff.mp d.2
          have hd : ((TauCeti.diagonalTorusEquiv F 2).symm d.1) ^ m = 1 := by
            rw [← map_pow, hd_pow, map_one]
          rw [hT_eq, MonoidHom.mem_ker, powMonoidHom_apply]
          exact congrFun hd i
        (⟨((TauCeti.diagonalTorusEquiv F 2).symm d.1) 0, hd_mem 0⟩,
         ⟨((TauCeti.diagonalTorusEquiv F 2).symm d.1) 1, hd_mem 1⟩)
      left_inv := fun p ↦ by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [MulEquiv.symm_apply_apply] <;> rfl
      right_inv := fun d ↦ by
        apply Subtype.ext
        have hfun : ![((TauCeti.diagonalTorusEquiv F 2).symm d.1) 0,
            ((TauCeti.diagonalTorusEquiv F 2).symm d.1) 1] =
            (TauCeti.diagonalTorusEquiv F 2).symm d.1 := by
          funext i
          fin_cases i <;> rfl
        change TauCeti.diagonalTorusEquiv F 2
          ![((TauCeti.diagonalTorusEquiv F 2).symm d.1) 0,
            ((TauCeti.diagonalTorusEquiv F 2).symm d.1) 1] = d.1
        rw [hfun, MulEquiv.apply_symm_apply]
      map_mul' := fun p q ↦ by
        apply Subtype.ext
        have hfun : ![(p * q).1.1, (p * q).2.1] = ![p.1.1, p.2.1] * ![q.1.1, q.2.1] := by
          funext i
          fin_cases i <;> rfl
        change TauCeti.diagonalTorusEquiv F 2 ![(p * q).1.1, (p * q).2.1] =
          TauCeti.diagonalTorusEquiv F 2 ![p.1.1, p.2.1] *
            TauCeti.diagonalTorusEquiv F 2 ![q.1.1, q.2.1]
        rw [hfun, map_mul] }
  exact eTU.symm.trans ((MulEquiv.prodCongr φ.symm φ.symm).trans mulProdEquiv)

/-- Over a finite field $F$, for every $m$ dividing $|F| - 1$, `TauCeti.diagonalTorus F 2` has a
unique subgroup $U \cong (\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/m\mathbb{Z})$ containing
every cyclic subgroup of `TauCeti.diagonalTorus F 2` of order $m$. -/
theorem existsUnique_diagonal_torsion_subgroup {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    ∃! U : Subgroup (TauCeti.diagonalTorus F 2),
      Nonempty (U ≃* Multiplicative (ZMod m × ZMod m)) ∧
        ∀ K : Subgroup (TauCeti.diagonalTorus F 2), IsCyclic K → Nat.card K = m → K ≤ U := by
  classical
  cases nonempty_fintype F
  have hm_pos : 0 < m := pos_of_dvd_card_sub_one hm
  obtain ⟨u, hu_ord⟩ := exists_unit_orderOf_eq hm
  have hu_pow_m : u ^ m = 1 := hu_ord ▸ pow_orderOf_eq_one u
  let T : Subgroup Fˣ := (powMonoidHom m : Fˣ →* Fˣ).ker
  have hT_eq : Subgroup.zpowers u = T := unit_torsion_eq_zpowers hm_pos hu_ord
  let U := diagonalTorsionSubgroup F m
  have hU_iso : Nonempty (U ≃* Multiplicative (ZMod m × ZMod m)) :=
    ⟨diagonalTorsionMulEquiv hm_pos hu_ord⟩
  have hU_contains :
      ∀ K : Subgroup (TauCeti.diagonalTorus F 2), IsCyclic K → Nat.card K = m → K ≤ U := by
    intro K _ hKcard x hxK
    rw [mem_diagonalTorsionSubgroup_iff, ← hKcard]
    exact congrArg Subtype.val
      (orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard (⟨x, hxK⟩ : K)))
  refine ⟨U, ⟨hU_iso, hU_contains⟩, ?_⟩
  rintro U' ⟨⟨iso'⟩, hU'_contains⟩
  have hle : U ≤ U' := by
    intro d hdU
    have hd_pow : d ^ m = 1 := mem_diagonalTorsionSubgroup_iff.mp hdU
    let p := (TauCeti.diagonalTorusEquiv F 2).symm d
    have hp_pow : p ^ m = 1 := by rw [← map_pow, hd_pow, map_one]
    have ht₁ : p 0 ∈ T := congrFun hp_pow 0
    have ht₂ : p 1 ∈ T := congrFun hp_pow 1
    have ht₁_mem : p 0 ∈ Subgroup.zpowers u := hT_eq.symm ▸ ht₁
    have ht₂_mem : p 1 ∈ Subgroup.zpowers u := hT_eq.symm ▸ ht₂
    have hfin_u : IsOfFinOrder u := isOfFinOrder_of_finite u
    rw [← hfin_u.mem_powers_iff_mem_zpowers] at ht₁_mem ht₂_mem
    obtain ⟨a, ha⟩ := ht₁_mem
    obtain ⟨b, hb⟩ := ht₂_mem
    let g₁ : TauCeti.diagonalTorus F 2 :=
      ⟨TauCeti.diagGL ![u, 1], diagGL_pair_mem_diagonalTorus u 1⟩
    let g₂ : TauCeti.diagonalTorus F 2 :=
      ⟨TauCeti.diagGL ![u, u ^ b], diagGL_pair_mem_diagonalTorus u (u ^ b)⟩
    have hord_g₁ : orderOf g₁ = m := by
      rw [← Subgroup.orderOf_coe, orderOf_diagGL_pair, hu_ord, orderOf_one, Nat.lcm_one_right]
    have hord_g₂ : orderOf g₂ = m := by
      rw [← Subgroup.orderOf_coe, orderOf_diagGL_pair, hu_ord]
      exact Nat.lcm_eq_left
        (orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm, pow_mul, hu_pow_m, one_pow]))
    have hg₁_mem : g₁ ∈ U' :=
      hU'_contains (Subgroup.zpowers g₁) inferInstance
        (by rw [Nat.card_zpowers, hord_g₁]) (Subgroup.mem_zpowers g₁)
    have hg₂_mem : g₂ ∈ U' :=
      hU'_contains (Subgroup.zpowers g₂) inferInstance
        (by rw [Nat.card_zpowers, hord_g₂]) (Subgroup.mem_zpowers g₂)
    have hd_eq : (d : GL (Fin 2) F) = TauCeti.diagGL ![u ^ a, u ^ b] := by
      have happ : (TauCeti.diagonalTorusEquiv F 2 p : GL (Fin 2) F) = d :=
        congrArg Subtype.val ((TauCeti.diagonalTorusEquiv F 2).apply_symm_apply d)
      rw [TauCeti.coe_diagonalTorusEquiv_apply] at happ
      have hp_eq : p = ![u ^ a, u ^ b] := by
        funext i
        fin_cases i
        · exact ha.symm
        · exact hb.symm
      rw [hp_eq] at happ
      exact happ.symm
    have hd_prod : d = g₁ ^ a * (g₂ * g₁⁻¹) := by ext : 1; rw [hd_eq]; simp [g₁, g₂]
    rw [hd_prod]
    exact U'.mul_mem (U'.pow_mem hg₁_mem a) (U'.mul_mem hg₂_mem (U'.inv_mem hg₁_mem))
  have hcard_eq : Nat.card U' ≤ Nat.card U := by
    obtain ⟨isoU⟩ := hU_iso
    rw [Nat.card_congr iso'.toEquiv, Nat.card_congr isoU.toEquiv]
  exact (Subgroup.eq_of_le_of_card_ge hle hcard_eq).symm

/-- Ambient-subgroup formulation: over a finite field $F$, for every $m$ dividing $|F| - 1$, there
is a unique subgroup $U \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ contained in
`TauCeti.diagonalTorus F 2` such that
$U \cong (\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/m\mathbb{Z})$ and $U$ contains every cyclic
subgroup of `TauCeti.diagonalTorus F 2` of order $m$. -/
theorem existsUnique_ambient_diagonal_torsion_subgroup {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    ∃! U : Subgroup (GL (Fin 2) F),
      U ≤ TauCeti.diagonalTorus F 2 ∧
        Nonempty (U ≃* Multiplicative (ZMod m × ZMod m)) ∧
        ∀ K : Subgroup (GL (Fin 2) F),
          K ≤ TauCeti.diagonalTorus F 2 → IsCyclic K → Nat.card K = m → K ≤ U := by
  obtain ⟨U₀, ⟨⟨iso₀⟩, hU₀_max⟩, hU₀_uniq⟩ := existsUnique_diagonal_torsion_subgroup (F := F) hm
  let U := U₀.map (TauCeti.diagonalTorus F 2).subtype
  have hU_le : U ≤ TauCeti.diagonalTorus F 2 := by
    rintro x ⟨y, -, rfl⟩
    exact y.2
  have hU_iso : Nonempty (U ≃* Multiplicative (ZMod m × ZMod m)) :=
    ⟨(U₀.equivMapOfInjective (TauCeti.diagonalTorus F 2).subtype Subtype.val_injective).symm.trans
      iso₀⟩
  have hU_max : ∀ K : Subgroup (GL (Fin 2) F),
      K ≤ TauCeti.diagonalTorus F 2 → IsCyclic K → Nat.card K = m → K ≤ U := by
    intro K hK_le hK_cyc hK_card
    let K' := K.subgroupOf (TauCeti.diagonalTorus F 2)
    let eK : K' ≃* K := K.subgroupOfEquivOfLe hK_le
    have hK'_cyc : IsCyclic K' := isCyclic_of_surjective eK.symm eK.symm.surjective
    have hK'_card : Nat.card K' = m := by
      rw [Nat.card_congr eK.toEquiv, hK_card]
    have hle' : K' ≤ U₀ := hU₀_max K' hK'_cyc hK'_card
    intro x hxK
    exact ⟨⟨x, hK_le hxK⟩, hle' hxK, rfl⟩
  refine ⟨U, ⟨hU_le, hU_iso, hU_max⟩, ?_⟩
  rintro U' ⟨hU'_le, ⟨iso'⟩, hU'_max⟩
  let U'₀ := U'.subgroupOf (TauCeti.diagonalTorus F 2)
  let eU' : U'₀ ≃* U' := U'.subgroupOfEquivOfLe hU'_le
  have hU'₀_eq : U'₀ = U₀ := by
    refine hU₀_uniq U'₀ ⟨⟨eU'.trans iso'⟩, fun K hK_cyc hK_card ↦ ?_⟩
    let K_amb := K.map (TauCeti.diagonalTorus F 2).subtype
    let eK : K ≃* K_amb :=
      K.equivMapOfInjective (TauCeti.diagonalTorus F 2).subtype Subtype.val_injective
    have hK_amb_le : K_amb ≤ TauCeti.diagonalTorus F 2 := by
      rintro x ⟨y, -, rfl⟩
      exact y.2
    have hK_amb_cyc : IsCyclic K_amb := isCyclic_of_surjective eK eK.surjective
    have hK_amb_card : Nat.card K_amb = m := by
      rw [← Nat.card_congr eK.toEquiv, hK_card]
    have hle_amb : K_amb ≤ U' := hU'_max K_amb hK_amb_le hK_amb_cyc hK_amb_card
    intro y hyK
    exact hle_amb ⟨y, hyK, rfl⟩
  calc
    U' = U'₀.map (TauCeti.diagonalTorus F 2).subtype :=
      (Subgroup.map_subgroupOf_eq_of_le hU'_le).symm
    _ = U := by rw [hU'₀_eq]

/-- Over any field $F$, if $H_1, H_2 \le \mathrm{TauCeti.diagonalTorus}\, F\, 2$ are distinct
diagonal subgroups and $g H_1 g^{-1} = H_2$ for some $g \in \mathrm{GL}(\mathrm{Fin}\,2, F)$, then
$g \in M(2, F)$. -/
theorem mem_monomialSubgroup_of_conj_eq {F : Type*} [Field F]
    {H₁ H₂ : Subgroup (GL (Fin 2) F)} (hH₁ : H₁ ≤ TauCeti.diagonalTorus F 2)
    (hH₂ : H₂ ≤ TauCeti.diagonalTorus F 2) (hne : H₁ ≠ H₂) {g : GL (Fin 2) F}
    (hconj : ConjAct.toConjAct g • H₁ = H₂) :
    g ∈ monomialSubgroup F := by
  have hex_nonscalar : ∃ t : Fin 2 → Fˣ, TauCeti.diagGL t ∈ H₁ ∧ t 0 ≠ t 1 := by
    by_contra! hall
    have hfix : ∀ h ∈ H₁, ConjAct.toConjAct g • h = h := by
      intro h hh
      obtain ⟨t, ht⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp (hH₁ hh)
      have ht_const : t = fun _ : Fin 2 ↦ t 0 := by
        funext i
        fin_cases i
        · rfl
        · exact (hall t (ht ▸ hh)).symm
      have hsc : h = Matrix.GeneralLinearGroup.scalar (Fin 2) (t 0) := by
        rw [← ht, ht_const, TauCeti.diagGL_const]
      rw [ConjAct.toConjAct_smul, hsc, ← Matrix.GeneralLinearGroup.scalar_commute (t 0) g,
        mul_inv_cancel_right]
    apply hne
    rw [← hconj]
    ext x
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    refine ⟨fun hx ↦ ⟨x, hx, hfix x hx⟩, ?_⟩
    rintro ⟨h, hh, rfl⟩
    rwa [hfix h hh]
  obtain ⟨t, ht₁, ht_ne⟩ := hex_nonscalar
  have hconj_diag : g * TauCeti.diagGL t * g⁻¹ ∈ TauCeti.diagonalTorus F 2 := by
    have hmem : ConjAct.toConjAct g • TauCeti.diagGL t ∈ H₂ := by
      rw [← hconj]
      exact Subgroup.smul_mem_pointwise_smul (TauCeti.diagGL t) (ConjAct.toConjAct g) H₁ ht₁
    rw [ConjAct.toConjAct_smul] at hmem
    exact hH₂ hmem
  have hsep : ∀ i j : Fin 2, i ≠ j →
      ∃ s : Fin 2 → Fˣ, g * TauCeti.diagGL s * g⁻¹ ∈ TauCeti.diagonalTorus F 2 ∧ s i ≠ s j := by
    intro i j hij
    refine ⟨t, hconj_diag, ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ht_ne
    · exact ht_ne.symm
    · exact absurd rfl hij
  exact mem_monomialSubgroup_iff_exists.mpr
    (TauCeti.exists_eq_diagGL_mul_permutationGL_of_forall_ne hsep)

end Papers.arxiv_2409_07244
