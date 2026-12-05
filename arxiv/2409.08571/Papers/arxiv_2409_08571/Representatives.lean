module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_08571.RepresentativesBasic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Primitive Conjugacy-Class Representatives

This module completes Section 5 (`misc`, lines 427--440) of Kumar--Venkataraman
(`arXiv:2409.08571`) on top of `RepresentativesBasic`, formalizing the primitivity characterization
in $N(2, q)$, sharp conjugacy-class representatives for primitive cube-free solvable $p'$-subgroups,
and disproofs and repairs for the Section 5 primitive discrepancies:

- `le_center_of_le_nonSplitTorus_of_card_dvd_sub_one`, `le_zpowers_add_one_of_le_nonSplitTorus`:
  every subgroup $L \le S(2, q)$ with $|L| \mid q - 1$ lies in $\langle h^{q+1} \rangle$ and in
  the center $Z(\mathrm{GL}(2, q))$.
- `imprimitive_norm_div_counterexample`: counterexample over $\mathbb{F}_3$ ($m = 4$) refuting the
  literal claim (`main.tex:433`) that imprimitivity of $H = L \rtimes P \le N(2, q)$ implies
  $|L| \nmid q - 1$.
- `isPrimitiveGL2Subgroup_iff_not_dvd_sub_one_of_le_nonSplitTorusNormalizer`: repaired primitivity
  criterion $H \le N(2, q)$ is primitive iff $|L| \nmid q - 1$.
- `primitive_rep_non_split_literal_counterexample`, `primitive_rep_non_split_torus_construct`,
  `primitive_rep_non_split_construct`, `exists_sylow_two_witness_in_nonSplitTorusNormalizer`:
  $\mathbb{F}_5$ ($m = 12$) counterexample to $H = \langle h^{(q^2-1)/m} \rangle P$
  (`main.tex:439`), repaired constructions using $m_{\mathrm{odd}}$, and explicit Sylow-$2$
  subgroups in $N(2, q)$.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 5, lines 427--440).

## Formalization Notes

- `main.tex:433`: states `"if H = L ⋊ P is imprimitive then |L| | q^2-1 but |L| ∤ q-1"`,
  interchanging *"primitive"* and *"imprimitive"* ($q = 3, m = 4$ counterexample
  `imprimitive_norm_div_counterexample`); repaired in
  `isPrimitiveGL2Subgroup_iff_not_dvd_sub_one_of_le_nonSplitTorusNormalizer`.
- `main.tex:439`: takes $H = \langle h^{(q^2-1)/m} \rangle P$ when $H \not\le S(2, q)$, yielding
  order $2m$ instead of $m$ when $2 \mid m$ ($q = 5, m = 12$ counterexample
  `primitive_rep_non_split_literal_counterexample`); repaired using $m_{\mathrm{odd}}$ in
  `primitive_rep_non_split_construct`.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Private subgroup, norm, and finite-field arithmetic helpers -/

section Helpers

private lemma nonSplitExtension_finite (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] : Finite E :=
  Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm

private lemma nonSplitTorus_finite (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] : Finite (TauCeti.GL2NonSplitTorus F E) :=
  have _ : Finite E := nonSplitExtension_finite F E
  Finite.of_equiv Eˣ (TauCeti.GL2NonSplitTorus.unitsEquiv (F := F) (E := E)).toEquiv

private lemma nonSplitTorus_isCyclic (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] : IsCyclic (TauCeti.GL2NonSplitTorus F E) :=
  have _ : Finite E := nonSplitExtension_finite F E
  (MulEquiv.isCyclic
    (TauCeti.GL2NonSplitTorus.unitsEquiv (F := F) (E := E)).symm).mpr inferInstance

private lemma normal_subgroup_of_le_nonSplitTorus {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {L P : Subgroup (GL (Fin 2) F)}
    (hLS : L ≤ TauCeti.GL2NonSplitTorus F E) (hPN : P ≤ nonSplitTorusNormalizer F E) :
    (L.subgroupOf (L ⊔ P)).Normal := by
  let S := TauCeti.GL2NonSplitTorus F E
  have _ : Finite S := nonSplitTorus_finite F E
  have _ : IsCyclic S := nonSplitTorus_isCyclic F E
  have hSN := nonSplitTorus_normal_in_normalizer F E
  have hHN : L ⊔ P ≤ nonSplitTorusNormalizer F E :=
    sup_le (hLS.trans (nonSplitTorus_le_normalizer F E)) hPN
  constructor
  intro ⟨l, _⟩ hlL ⟨g, hgH⟩
  rw [Subgroup.mem_subgroupOf] at hlL ⊢
  have hconjS : g * l * g⁻¹ ∈ S :=
    Subgroup.mem_subgroupOf.mp (hSN.conj_mem ⟨l, nonSplitTorus_le_normalizer _ _ (hLS hlL)⟩
      (hLS hlL) ⟨g, hHN hgH⟩)
  have hord_l : l ^ Nat.card L = 1 := by
    have hdvd : orderOf (⟨l, hlL⟩ : L) ∣ Nat.card L := orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk] at hdvd
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hconj_pow : (g * l * g⁻¹) ^ Nat.card L = 1 := by
    rw [← MulAut.conj_apply g l, ← map_pow, MulAut.conj_apply, hord_l, mul_one, mul_inv_cancel]
  have hcard_z : Nat.card (Subgroup.zpowers (⟨g * l * g⁻¹, hconjS⟩ : S)) ∣ Nat.card L := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk]
    exact orderOf_dvd_iff_pow_eq_one.mpr hconj_pow
  let L₀ : Subgroup S := L.subgroupOf S
  have hL₀_card : Nat.card L₀ = Nat.card L :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLS).toEquiv
  have hle_L₀ : Subgroup.zpowers (⟨g * l * g⁻¹, hconjS⟩ : S) ≤ L₀ := by
    rw [IsCyclic.subgroup_le_iff_natCard_dvd, hL₀_card]
    exact hcard_z
  have hmem : (⟨g * l * g⁻¹, hconjS⟩ : S) ∈ L₀ := hle_L₀ (Subgroup.mem_zpowers _)
  exact Subgroup.mem_subgroupOf.mp hmem

private lemma natCard_sup_mul_inf_of_normal {G : Type*} [Group G]
    {L P : Subgroup G} (hnorm : (L.subgroupOf (L ⊔ P)).Normal) :
    Nat.card ↥(L ⊔ P) * Nat.card ↥(L ⊓ P) = Nat.card L * Nat.card P := by
  let H := L ⊔ P
  let Lh := L.subgroupOf H
  let Ph := P.subgroupOf H
  have _ : Lh.Normal := hnorm
  let φ : P →* H ⧸ Lh := (QuotientGroup.mk' Lh).comp (Subgroup.inclusion le_sup_right)
  have htop : Lh ⊔ Ph = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype,
      Subgroup.map_subgroupOf_eq_of_le (le_sup_left : L ≤ H),
      Subgroup.map_subgroupOf_eq_of_le (le_sup_right : P ≤ H)]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Lh q
    have hx : x ∈ (Lh : Set H) * (Ph : Set H) := by
      rw [← Subgroup.normal_mul Lh Ph, htop]
      exact Subgroup.mem_top x
    obtain ⟨l, hl, p, hp, rfl⟩ := Set.mem_mul.mp hx
    refine ⟨⟨p.1, Subgroup.mem_subgroupOf.mp hp⟩, ?_⟩
    change QuotientGroup.mk' Lh p = QuotientGroup.mk' Lh (l * p)
    have hl1 : QuotientGroup.mk' Lh l = 1 := (QuotientGroup.eq_one_iff _).mpr hl
    rw [map_mul, hl1, one_mul]
  have hker : φ.ker = (L ⊓ P).subgroupOf P := by
    ext ⟨x, hxP⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    change QuotientGroup.mk' Lh ⟨x, le_sup_right (a := L) (b := P) hxP⟩ = 1 ↔ x ∈ L ∧ x ∈ P
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨fun h ↦ ⟨h, hxP⟩, fun h ↦ h.1⟩
  have hrange : φ.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  have hcard_im : Nat.card (P ⧸ φ.ker) = Nat.card (H ⧸ Lh) :=
    Nat.card_congr ((QuotientGroup.quotientKerEquivRange φ).trans
      ((MulEquiv.subgroupCongr hrange).trans Subgroup.topEquiv)).toEquiv
  have hP_mul : Nat.card ↥(L ⊓ P) * Nat.card (H ⧸ Lh) = Nat.card P := by
    have hm := φ.ker.card_mul_index
    rw [Subgroup.index_eq_card, hcard_im, hker,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : L ⊓ P ≤ P)).toEquiv] at hm
    exact hm
  have hH_mul : Nat.card L * Nat.card (H ⧸ Lh) = Nat.card H := by
    have hm := Lh.card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : L ≤ H)).toEquiv,
      Subgroup.index_eq_card] at hm
    exact hm
  calc Nat.card H * Nat.card ↥(L ⊓ P)
      = (Nat.card L * Nat.card (H ⧸ Lh)) * Nat.card ↥(L ⊓ P) := by rw [hH_mul]
    _ = Nat.card L * (Nat.card ↥(L ⊓ P) * Nat.card (H ⧸ Lh)) := by ring
    _ = Nat.card L * Nat.card P := by rw [hP_mul]

private lemma coprime_ringChar_of_le_nonSplitTorus {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {L : Subgroup (GL (Fin 2) F)}
    (hLS : L ≤ TauCeti.GL2NonSplitTorus F E) :
    (ringChar F).Coprime (Nat.card L) := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hn⟩ := FiniteField.card F p
  have hp_dvd_F : p ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hn.2]
    exact dvd_pow_self p n.ne_zero
  have hcop_sq : p.Coprime (Nat.card F ^ 2 - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hq1 : 1 ≤ Nat.card F ^ 2 := one_le_pow₀ Finite.one_lt_card.le
    have h1 : p ∣ 1 := by
      have hs := Nat.dvd_sub (dvd_pow hp_dvd_F (by decide : 2 ≠ 0)) hdvd
      rwa [Nat.sub_sub_self hq1] at hs
    exact hp.not_dvd_one h1
  have hdvdL : Nat.card L ∣ Nat.card F ^ 2 - 1 := by
    rw [← TauCeti.GL2NonSplitTorus.natCard_eq (F := F) (E := E)]
    exact Subgroup.card_dvd_of_le hLS
  exact hcop_sq.coprime_dvd_right hdvdL

private lemma scalar_mulVec_eq {F : Type*} [Field F] (a : Fˣ) (v : Fin 2 → F) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1.mulVec v = (a : F) • v := by
  ext i
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]

private lemma ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Finite F]
    (hq : Odd (Nat.card F)) : ringChar F ≠ 2 := by
  intro h2
  have _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨d, -, hcardF⟩ := FiniteField.card F (ringChar F)
  rw [h2, ← Nat.card_eq_fintype_card] at hcardF
  have h2q : 2 ∣ Nat.card F := hcardF ▸ dvd_pow_self 2 d.ne_zero
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2q)) hq

private lemma neg_one_ne_one_of_odd_card {F : Type*} [Field F] [Finite F]
    (hq : Odd (Nat.card F)) : (-1 : Fˣ) ≠ 1 := by
  intro h
  have hv : (-1 : F) = 1 := congrArg Units.val h
  have h2 : ((2 : ℕ) : F) = 0 := by linear_combination -hv
  have hdvd2 : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2
  have hp2 : ringChar F = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left
      (CharP.char_is_prime F (ringChar F)).ne_one
  exact ringChar_ne_two_of_odd_card hq hp2

private lemma eq_scalar_neg_one_of_sq_mem_nonSplitTorus {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {g : GL (Fin 2) F}
    (hgS : g ^ 2 ∈ TauCeti.GL2NonSplitTorus F E) (hord : orderOf (g ^ 2) = 2)
    (hneg : (-1 : Fˣ) ≠ 1) :
    g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := by
  let S := TauCeti.GL2NonSplitTorus F E
  have _ : Finite S := nonSplitTorus_finite F E
  have _ : IsCyclic S := nonSplitTorus_isCyclic F E
  have hneg_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) ∈ S :=
    TauCeti.GL2NonSplitTorus.scalar_mem (-1 : Fˣ)
  have hord_neg : orderOf (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) = 2 := by
    refine orderOf_eq_prime (by rw [← map_pow, neg_one_sq, map_one]) fun h1 ↦ ?_
    exact hneg (scalar_fin_two_inj (h1.trans (map_one _).symm))
  have h2S : 2 ∣ Nat.card S := by
    have hd := orderOf_dvd_natCard
      (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ), hneg_mem⟩ : S)
    rwa [Subgroup.orderOf_mk, hord_neg] at hd
  obtain ⟨_, _, hU₂_uniq⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard h2S
  have heq_sub : Subgroup.zpowers (⟨g ^ 2, hgS⟩ : S) =
      Subgroup.zpowers (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ), hneg_mem⟩ : S) := by
    refine (hU₂_uniq _ ?_).trans (hU₂_uniq _ ?_).symm
    · change Nat.card ↥(Subgroup.zpowers (⟨g ^ 2, hgS⟩ : S)) = 2
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord]
    · change Nat.card ↥(Subgroup.zpowers
        (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ), hneg_mem⟩ : S)) = 2
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord_neg]
  have hmem : (⟨g ^ 2, hgS⟩ : S) ∈ Subgroup.zpowers
      (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ), hneg_mem⟩ : S) :=
    heq_sub ▸ Subgroup.mem_zpowers _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hm' : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) ^ m = g ^ 2 :=
    congrArg Subtype.val hm
  have hsq_s : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq, ← map_pow, neg_one_sq, map_one]
  rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · exfalso
    have h1 : g ^ 2 = 1 := by
      rw [← hm', hr, ← two_mul, _root_.zpow_mul, hsq_s, _root_.one_zpow]
    rw [h1, orderOf_one] at hord
    omega
  · have h1 : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) ^ m =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := by
      rw [hr, _root_.zpow_add, _root_.zpow_mul, hsq_s, _root_.one_zpow, one_mul, zpow_one]
    exact hm'.symm.trans h1

private lemma card_zpowers_pow_div {G : Type*} [Group G] [Finite G] {h : G} {N m : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hmN : m ∣ N) (ho : orderOf h = N) :
    Nat.card ↥(Subgroup.zpowers (h ^ (N / m))) = m := by
  obtain ⟨t, rfl⟩ := hmN
  have ht : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hN
  rw [Nat.card_zpowers, Nat.mul_div_cancel_left t hm, orderOf_pow, ho,
    Nat.gcd_eq_right (dvd_mul_left t m), Nat.mul_div_left m ht]

private lemma zmod3_neg_one_ne_one : (-1 : (ZMod 3)ˣ) ≠ 1 :=
  fun h ↦ absurd (congrArg Units.val h) (by decide)

private lemma zmod5_neg_one_ne_one : (-1 : (ZMod 5)ˣ) ≠ 1 :=
  fun h ↦ absurd (congrArg Units.val h) (by decide)

end Helpers

/-! ### 3. Primitive class representatives (`main.tex:427-440`) -/

section PrimitiveRepresentatives

/-- **Section 5 (`main.tex:431`)**: Any subgroup $L \le S(2, q)$ whose order divides $q - 1$ is
central in $\mathrm{GL}(2, q)$. -/
theorem le_center_of_le_nonSplitTorus_of_card_dvd_sub_one {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {L : Subgroup (GL (Fin 2) F)}
    (hLS : L ≤ TauCeti.GL2NonSplitTorus F E) (hdvd : Nat.card L ∣ Nat.card F - 1) :
    L ≤ Subgroup.center (GL (Fin 2) F) := by
  intro y hyL
  obtain ⟨x, rfl⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp (hLS hyL)
  have hy_ord : orderOf (TauCeti.GL2NonSplitTorusHom F E x) ∣ Nat.card L := by
    simpa [Subgroup.orderOf_mk] using orderOf_dvd_natCard
      (⟨TauCeti.GL2NonSplitTorusHom F E x, hyL⟩ : L)
  have hx_pow : x ^ (Nat.card F - 1) = 1 := by
    apply TauCeti.GL2NonSplitTorus.gl2NonSplitTorusHom_injective (F := F) (E := E)
    rw [map_pow, map_one]
    exact orderOf_dvd_iff_pow_eq_one.mp (hy_ord.trans hdvd)
  have hx_q : (x : E) ^ Nat.card F = (x : E) := by
    have hq1 : Nat.card F - 1 + 1 = Nat.card F :=
      Nat.sub_add_cancel (Nat.one_le_of_lt (Finite.one_lt_card (α := F)))
    have hx' : (x : E) ^ (Nat.card F - 1) = 1 := congrArg Units.val hx_pow
    rw [← hq1, pow_succ, hx', one_mul]
  obtain ⟨c, hc⟩ := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (K := F) (L := E) (x : E)).mp hx_q
  have hc0 : c ≠ 0 := by rintro rfl; exact x.ne_zero (by rw [← hc, map_zero])
  let cu := Units.mk0 c hc0
  have hxu : x = Units.map (algebraMap F E : F →* E) cu := Units.ext hc.symm
  rw [hxu, TauCeti.GL2NonSplitTorus.gl2NonSplitTorusHom_map_algebraMap]
  exact TauCeti.scalar_mem_center cu

/-- **Section 5 (`main.tex:431`)**: If $S(2, q) = \langle h \rangle$, then $\langle h^{q+1}
\rangle$ has order $q - 1$, is central in $\mathrm{GL}(2, q)$, and contains every subgroup
$L \le S(2, q)$ with $|L| \mid q - 1$. -/
theorem le_zpowers_add_one_of_le_nonSplitTorus {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {h : GL (Fin 2) F}
    (hhS : h ∈ TauCeti.GL2NonSplitTorus F E) (hh_ord : orderOf h = Nat.card F ^ 2 - 1) :
    let Z := Subgroup.zpowers (h ^ (Nat.card F + 1))
    Z ≤ TauCeti.GL2NonSplitTorus F E ∧ Nat.card Z = Nat.card F - 1 ∧
      Z ≤ Subgroup.center (GL (Fin 2) F) ∧
      ∀ {L : Subgroup (GL (Fin 2) F)},
        L ≤ TauCeti.GL2NonSplitTorus F E → Nat.card L ∣ Nat.card F - 1 → L ≤ Z := by
  let S := TauCeti.GL2NonSplitTorus F E
  have _ : Finite S := nonSplitTorus_finite F E
  have _ : IsCyclic S := nonSplitTorus_isCyclic F E
  let Z := Subgroup.zpowers (h ^ (Nat.card F + 1))
  have hZS : Z ≤ S := Subgroup.zpowers_le.mpr (S.pow_mem hhS _)
  have hq1 : 1 ≤ Nat.card F := Finite.one_lt_card.le
  have hq_sq1 : 1 ≤ Nat.card F ^ 2 := one_le_pow₀ hq1
  have hsq : Nat.card F ^ 2 - 1 = (Nat.card F - 1) * (Nat.card F + 1) := by
    zify [hq1, hq_sq1]
    ring
  have hcardZ : Nat.card Z = Nat.card F - 1 := by
    rw [Nat.card_zpowers, orderOf_pow, hh_ord, hsq, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have hZ_center : Z ≤ Subgroup.center (GL (Fin 2) F) :=
    le_center_of_le_nonSplitTorus_of_card_dvd_sub_one hZS (hcardZ ▸ dvd_rfl)
  refine ⟨hZS, hcardZ, hZ_center, fun {L} hLS hdvdL ↦ ?_⟩
  let Ls := L.subgroupOf S
  let Zs := Z.subgroupOf S
  have hle_sub : Ls ≤ Zs := by
    rw [IsCyclic.subgroup_le_iff_natCard_dvd,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLS).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZS).toEquiv, hcardZ]
    exact hdvdL
  intro x hx
  have hxZ : (⟨x, hLS hx⟩ : S) ∈ Zs := hle_sub (Subgroup.mem_subgroupOf.mpr hx)
  exact Subgroup.mem_subgroupOf.mp hxZ

/-- **Literal Counterexample to `main.tex:433`**:
Over $\mathbb{F}_3$ (`ZMod 3`, $q = 3, m = 4$), the unique subgroup $H \le S(2, 3) \le N(2, 3)$
of order $4$ decomposes as $H = L \rtimes P$ with $L = \perp$ ($|L| = 1$) and $P = H$. Yet $H$ is
imprimitive while $|L| = 1 \mid 3 - 1$, refuting the literal claim `"if H = L ⋊ P is imprimitive
then |L| | q^2-1 but |L| ∤ q-1"` on `main.tex:433`. -/
theorem imprimitive_norm_div_counterexample :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 3) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 3) E)
      (H L P : Subgroup (GL (Fin 2) (ZMod 3))),
      H ≤ nonSplitTorusNormalizer (ZMod 3) E ∧ Nat.Cubefree (Nat.card H) ∧
      (ringChar (ZMod 3)).Coprime (Nat.card H) ∧
      L ≤ TauCeti.GL2NonSplitTorus (ZMod 3) E ∧ (L.subgroupOf H).Normal ∧
      P ≤ H ∧ IsPGroup 2 P ∧ Odd (Nat.card L) ∧ Disjoint L P ∧ L ⊔ P = H ∧
      IsImprimitiveGL2Subgroup H ∧ Nat.card L ∣ Nat.card (ZMod 3) - 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 3)
  let S := TauCeti.GL2NonSplitTorus (ZMod 3) E
  have _ : Finite S := nonSplitTorus_finite (ZMod 3) E
  have _ : IsCyclic S := nonSplitTorus_isCyclic (ZMod 3) E
  have hcardS : Nat.card S = 8 := by
    rw [TauCeti.GL2NonSplitTorus.natCard_eq, Nat.card_zmod]
    norm_num
  obtain ⟨H₀, hcardH₀, -⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard
    (G := S) (by rw [hcardS]; norm_num : 4 ∣ Nat.card S)
  let H : Subgroup (GL (Fin 2) (ZMod 3)) := H₀.map S.subtype
  have hHS : H ≤ S := Subgroup.map_subtype_le H₀
  have hHN : H ≤ nonSplitTorusNormalizer (ZMod 3) E :=
    hHS.trans (nonSplitTorus_le_normalizer (ZMod 3) E)
  have hcardH : Nat.card H = 4 := by
    rw [← hcardH₀]
    exact (Nat.card_congr (H₀.equivMapOfInjective S.subtype S.subtype_injective).toEquiv).symm
  have hcubeH : Nat.Cubefree (Nat.card H) := by
    rw [hcardH]
    exact cubefree_of_dvd_four (by decide) dvd_rfl
  have hcopH : (ringChar (ZMod 3)).Coprime (Nat.card H) := by
    rw [hcardH, ZMod.ringChar_zmod_n]
    decide
  have _ : IsCyclic H :=
    (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hHS).symm).mpr inferInstance
  obtain ⟨⟨g, hgH⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have hg_ord4 : orderOf g = 4 := by simpa [Subgroup.orderOf_mk, hcardH] using hg_ord
  have hH_zpow : H = Subgroup.zpowers g := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgH)
    rw [Nat.card_zpowers, hg_ord4, hcardH]
  have hirrH : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup H := by
    intro hred
    obtain ⟨C, hCD⟩ := exists_conj_le_diagonalTorus_of_isReducible hred hcopH
    have hmemD : C * g * C⁻¹ ∈ TauCeti.diagonalTorus (ZMod 3) 2 :=
      hCD (Subgroup.smul_mem_pointwise_smul g (MulAut.conj C) H hgH)
    obtain ⟨d₁, d₂, hd⟩ := mem_diagonalTorus_iff_exists_dia.mp hmemD
    have hd₁_sq : d₁ ^ 2 = 1 := by
      have hc : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_units, Nat.card_zmod]
      rw [← hc]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard d₁)
    have hd₂_sq : d₂ ^ 2 = 1 := by
      have hc : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_units, Nat.card_zmod]
      rw [← hc]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard d₂)
    have hsq1 : (C * g * C⁻¹) ^ 2 = 1 := by rw [hd, dia_pow, hd₁_sq, hd₂_sq, dia_one_one]
    have hg_sq1 : g ^ 2 = 1 := by
      rw [← (MulAut.conj C).orderOf_eq g] at hg_ord4
      have hdvd := hg_ord4 ▸ orderOf_dvd_iff_pow_eq_one.mpr hsq1
      omega
    have hdvd : 4 ∣ 2 := hg_ord4 ▸ orderOf_dvd_iff_pow_eq_one.mpr hg_sq1
    omega
  have hg_sq : g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ) :=
    eq_scalar_neg_one_of_sq_mem_nonSplitTorus (S.pow_mem (hHS hgH) 2)
      (by rw [orderOf_pow, hg_ord4]; norm_num) zmod3_neg_one_ne_one
  have himpH : IsImprimitiveGL2Subgroup H := by
    rw [hH_zpow]
    exact isImprimitive_of_sq_scalar_of_irreducible_finite (isOfFinOrder_of_finite g)
      (hH_zpow ▸ hirrH) hg_sq
  have hbot_norm : ((⊥ : Subgroup (GL (Fin 2) (ZMod 3))).subgroupOf H).Normal :=
    ⟨fun ⟨x, _⟩ hx ⟨y, _⟩ ↦ by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at hx ⊢
      change x = 1 at hx
      change y * x * y⁻¹ = 1
      rw [hx, mul_one, mul_inv_cancel]⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, H, ⊥, H, hHN, hcubeH, hcopH, bot_le,
    hbot_norm, le_rfl, IsPGroup.iff_card.mpr ⟨2, hcardH⟩, by simp, disjoint_bot_left,
    bot_sup_eq H, himpH, by simp⟩

/-- **Repaired Primitivity Criterion (`main.tex:431-435`)**:
For any cube-free subgroup $H \le N(2, q)$ decomposed as $H = L \rtimes P$ with $L \le S(2, q)$
of odd order and $P$ a $2$-group, $H$ is primitive if and only if $|L| \nmid q - 1$. -/
theorem isPrimitiveGL2Subgroup_iff_not_dvd_sub_one_of_le_nonSplitTorusNormalizer
    {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {H L P : Subgroup (GL (Fin 2) F)}
    (hHN : H ≤ nonSplitTorusNormalizer F E) (hcube : Nat.Cubefree (Nat.card H))
    (hLS : L ≤ TauCeti.GL2NonSplitTorus F E) (hLnorm : (L.subgroupOf H).Normal)
    (hPH : P ≤ H) (hP2 : IsPGroup 2 P) (hLodd : Odd (Nat.card L))
    (hdisj : Disjoint L P) (hsup : L ⊔ P = H) :
    IsPrimitiveGL2Subgroup H ↔ ¬ (Nat.card L ∣ Nat.card F - 1) := by
  let S := TauCeti.GL2NonSplitTorus F E
  have _ : Finite S := nonSplitTorus_finite F E
  have _ : IsCyclic S := nonSplitTorus_isCyclic F E
  have hcardH_mul : Nat.card H = Nat.card L * Nat.card P :=
    natCard_mul_normal_disjoint_sup hPH hLnorm hdisj hsup
  have hvecl_eig {u : GL (Fin 2) F} (hu : u ^ 2 = 1) :
      ∃ v : Fin 2 → F, v ≠ 0 ∧ ∃ c : F, u.1.mulVec v = c • v := by
    let v₀ : Fin 2 → F := ![1, 0]
    have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    by_cases hw : v₀ + u.1.mulVec v₀ = 0
    · refine ⟨v₀, hv₀, -1, ?_⟩
      ext i
      have hwi := congr_fun hw i
      simp only [Pi.add_apply, Pi.zero_apply] at hwi
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
      exact eq_neg_of_add_eq_zero_right hwi
    · refine ⟨v₀ + u.1.mulVec v₀, hw, 1, ?_⟩
      rw [one_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Units.val_mul, ← sq, hu,
        Units.val_one, Matrix.one_mulVec, add_comm]
  let hstabSubgroup (v : Fin 2 → F) (_ : v ≠ 0) : Subgroup (GL (Fin 2) F) :=
    { carrier := { m : GL (Fin 2) F | ∃ d : F, m.1.mulVec v = d • v }
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro m₁ m₂ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
        exact ⟨d₁ * d₂, by
          rw [Units.val_mul, ← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, h₁, smul_smul,
            mul_comm]⟩
      inv_mem' := by
        rintro m ⟨d, hm⟩
        have hd0 : d ≠ 0 := by
          rintro rfl; rw [zero_smul] at hm
          have h1 : (m⁻¹ * m).1.mulVec v = 0 := by
            rw [Units.val_mul, ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_zero]
          rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h1
          exact ‹v ≠ 0› h1
        refine ⟨d⁻¹, ?_⟩
        have h1 : m⁻¹.1.mulVec (m.1.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
        calc m⁻¹.1.mulVec v
            = m⁻¹.1.mulVec ((d⁻¹ * d) • v) := by rw [inv_mul_cancel₀ hd0, one_smul]
          _ = d⁻¹ • (m⁻¹.1.mulVec (m.1.mulVec v)) := by rw [← smul_smul, hm, Matrix.mulVec_smul]
          _ = d⁻¹ • v := by rw [h1] }
  constructor
  · intro hprim hdvdL
    have hLZ : L ≤ Subgroup.center (GL (Fin 2) F) :=
      le_center_of_le_nonSplitTorus_of_card_dvd_sub_one hLS hdvdL
    obtain ⟨k, hk⟩ := hP2.exists_card_eq
    have hk_le : k ≤ 2 := by
      have hdvdP : 2 ^ k ∣ Nat.card H := hk ▸ hcardH_mul ▸ dvd_mul_left _ _
      by_contra hk_gt
      have h8 : 2 ^ 3 ∣ Nat.card H := (pow_dvd_pow 2 (by omega : 3 ≤ k)).trans hdvdP
      exact Nat.cubefree_iff.mp hcube 2 Nat.prime_two h8
    have hred_of_le_center_sup {Z : Subgroup (GL (Fin 2) F)} {u : GL (Fin 2) F}
        (hZ : Z ≤ Subgroup.center (GL (Fin 2) F)) (hu : u ^ 2 = 1)
        (hsupZ : Z ⊔ Subgroup.zpowers u = H) : False := by
      obtain ⟨v, hv0, c, hc⟩ := hvecl_eig hu
      apply (isPrimitiveGL2Subgroup_iff.mp hprim).1
      refine ⟨v, hv0, fun m hmH ↦ ?_⟩
      have hle : H ≤ hstabSubgroup v hv0 := by
        rw [← hsupZ]
        refine sup_le ?_ (Subgroup.zpowers_le.mpr ⟨c, hc⟩)
        intro z hzZ
        obtain ⟨a, rfl⟩ := mem_center_GL2_iff_scalar.mp (hZ hzZ)
        exact ⟨(a : F), scalar_mulVec_eq a v⟩
      exact hle hmH
    interval_cases k
    · rw [pow_zero] at hk
      have hPbot : P = ⊥ := Subgroup.card_eq_one.mp hk
      have hHL : H = L := by rw [← hsup, hPbot, sup_bot_eq]
      exact hred_of_le_center_sup (hHL ▸ hLZ) (one_pow 2)
        (by rw [Subgroup.zpowers_one_eq_bot, sup_bot_eq, hHL])
    · rw [pow_one] at hk
      have _ : IsCyclic P := isCyclic_of_prime_card hk
      obtain ⟨⟨g, hgP⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
      have hPz : P = Subgroup.zpowers g := by
        symm
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgP)
        rw [Nat.card_zpowers, ← Subgroup.orderOf_mk (H := P) g hgP, hg_ord, hk]
      have hg_sq : g ^ 2 = 1 := by
        have ho : orderOf g = 2 := by simpa [Subgroup.orderOf_mk, hk] using hg_ord
        have h := pow_orderOf_eq_one g
        rwa [ho] at h
      exact hred_of_le_center_sup hLZ hg_sq (hPz ▸ hsup)
    · rw [show (2 ^ 2 : ℕ) = 4 by norm_num] at hk
      have hPN : P ≤ nonSplitTorusNormalizer F E := hPH.trans hHN
      have hq_odd : Odd (Nat.card F) := by
        by_contra hev
        have hq2 : 2 ∣ Nat.card F := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        have hP_dvd_N : 4 ∣ 2 * (Nat.card F ^ 2 - 1) := by
          rw [← hk, ← natCard_nonSplitTorusNormalizer (F := F) (E := E)]
          exact Subgroup.card_dvd_of_le hPN
        have h2_dvd_sq1 : 2 ∣ Nat.card F ^ 2 - 1 := by omega
        have h2_dvd_sq : 2 ∣ Nat.card F ^ 2 := dvd_pow hq2 (by decide)
        have hq1 : 1 ≤ Nat.card F ^ 2 := one_le_pow₀ Finite.one_lt_card.le
        have h1 : 2 ∣ 1 := by
          have hs := Nat.dvd_sub h2_dvd_sq h2_dvd_sq1
          rwa [Nat.sub_sub_self hq1] at hs
        omega
      have hneg_ne : (-1 : Fˣ) ≠ 1 := neg_one_ne_one_of_odd_card hq_odd
      have hneg_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) ∈ S :=
        TauCeti.GL2NonSplitTorus.scalar_mem (-1 : Fˣ)
      have hord_neg : orderOf (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) = 2 := by
        refine orderOf_eq_prime (by rw [← map_pow, neg_one_sq, map_one]) fun h1 ↦ ?_
        exact hneg_ne (scalar_fin_two_inj (h1.trans (map_one _).symm))
      have hcardS_even : 2 ∣ Nat.card S := by
        rw [TauCeti.GL2NonSplitTorus.natCard_eq]
        have hq1 : 1 ≤ Nat.card F := Finite.one_lt_card.le
        have hq_sub : 2 ∣ Nat.card F - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one)
        have hq_sq : Nat.card F ^ 2 - 1 = (Nat.card F - 1) * (Nat.card F + 1) := by
          zify [hq1, one_le_pow₀ hq1]
          ring
        rw [hq_sq]
        exact hq_sub.mul_right _
      by_cases hPcyc : IsCyclic P
      · obtain ⟨⟨g, hgP⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
        have ho_g : orderOf g = 4 := by simpa [Subgroup.orderOf_mk, hk] using hg_ord
        have hPz : P = Subgroup.zpowers g := by
          symm
          apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgP)
          rw [Nat.card_zpowers, ho_g, hk]
        have hg_sq : g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := by
          by_cases hgS : g ∈ S
          · exact eq_scalar_neg_one_of_sq_mem_nonSplitTorus (S.pow_mem hgS 2)
              (by rw [orderOf_pow, ho_g]; norm_num) hneg_ne
          · have hg_coset : inNonSplitCoset (F := F) (E := E) g :=
              inNonSplitCoset_iff.mpr ((mem_nonSplitTorusNormalizer_iff.mp (hPN hgP)).resolve_left
                hgS)
            obtain ⟨x, hx⟩ := inNonSplitCoset_iff_exists_hom.mp hg_coset
            have h4 : g ^ 4 = 1 := ho_g ▸ pow_orderOf_eq_one g
            have hne2 : g ^ 2 ≠ 1 := fun h2 ↦ by
              have hdvd : 4 ∣ 2 := ho_g ▸ orderOf_dvd_iff_pow_eq_one.mpr h2
              omega
            have hsq_norm : g ^ 2 =
                Matrix.GeneralLinearGroup.scalar (Fin 2) (TauCeti.Algebra.normUnits F x) := by
              rw [hx]
              exact nonSplitCoset_sq x
            have hc_sq : (TauCeti.Algebra.normUnits F x) ^ 2 = 1 := by
              apply scalar_fin_two_inj
              rw [map_pow, ← hsq_norm, ← pow_mul, show 2 * 2 = 4 by norm_num, h4, map_one]
            have hc_ne : TauCeti.Algebra.normUnits F x ≠ 1 :=
              fun h1 ↦ hne2 (by rw [hsq_norm, h1, map_one])
            have hc_neg : TauCeti.Algebra.normUnits F x = -1 := by
              have hval_sq : ((TauCeti.Algebra.normUnits F x : Fˣ) : F) ^ 2 = 1 := by
                simpa using congrArg Units.val hc_sq
              have hval_ne : ((TauCeti.Algebra.normUnits F x : Fˣ) : F) ≠ 1 :=
                fun h ↦ hc_ne (Units.ext h)
              have hprod : (((TauCeti.Algebra.normUnits F x : Fˣ) : F) - 1) *
                  (((TauCeti.Algebra.normUnits F x : Fˣ) : F) + 1) = 0 := by
                linear_combination hval_sq
              exact Units.ext (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_left
                (sub_ne_zero.mpr hval_ne)))
            rwa [hc_neg] at hsq_norm
        have hPz_irr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup P := by
          intro hPred
          rcases hPred with ⟨v, hv0, hv⟩
          apply (isPrimitiveGL2Subgroup_iff.mp hprim).1
          refine ⟨v, hv0, fun m hmH ↦ ?_⟩
          have hle : H ≤ hstabSubgroup v hv0 := by
            rw [← hsup]
            refine sup_le ?_ fun g hg ↦ hv g hg
            intro z hzL
            obtain ⟨a, rfl⟩ := mem_center_GL2_iff_scalar.mp (hLZ hzL)
            exact ⟨(a : F), scalar_mulVec_eq a v⟩
          exact hle hmH
        have hPimp := isImprimitive_of_sq_scalar_of_irreducible_finite (isOfFinOrder_of_finite g)
          (hPz ▸ hPz_irr) hg_sq
        rcases isImprimitiveGL2Subgroup_iff.mp hPimp with ⟨_, V₁, V₂, hdim1, hdim2, hcompl, hperm⟩
        let M : Subgroup (GL (Fin 2) F) :=
          { carrier := { m : GL (Fin 2) F |
              (Submodule.map (Matrix.mulVecLin m.1) V₁ = V₁ ∧
                Submodule.map (Matrix.mulVecLin m.1) V₂ = V₂) ∨
              (Submodule.map (Matrix.mulVecLin m.1) V₁ = V₂ ∧
                Submodule.map (Matrix.mulVecLin m.1) V₂ = V₁) }
            one_mem' := Or.inl ⟨by simp, by simp⟩
            mul_mem' := by
              intro m₁ m₂ hm₁ hm₂
              have hcomp (W : Submodule F (Fin 2 → F)) :
                  Submodule.map (Matrix.mulVecLin (m₁ * m₂).1) W =
                    Submodule.map (Matrix.mulVecLin m₁.1)
                      (Submodule.map (Matrix.mulVecLin m₂.1) W) := by
                rw [← Submodule.map_comp]
                congr 1
                ext v i
                simp [Units.val_mul]
              rcases hm₁ with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
                rcases hm₂ with ⟨h21, h22⟩ | ⟨h21, h22⟩
              · exact Or.inl ⟨by rw [hcomp, h21, h11], by rw [hcomp, h22, h12]⟩
              · exact Or.inr ⟨by rw [hcomp, h21, h12], by rw [hcomp, h22, h11]⟩
              · exact Or.inr ⟨by rw [hcomp, h21, h11], by rw [hcomp, h22, h12]⟩
              · exact Or.inl ⟨by rw [hcomp, h21, h12], by rw [hcomp, h22, h11]⟩
            inv_mem' := by
              intro m hm
              have hcomp (W : Submodule F (Fin 2 → F)) :
                  Submodule.map (Matrix.mulVecLin m⁻¹.1)
                    (Submodule.map (Matrix.mulVecLin m.1) W) = W := by
                rw [← Submodule.map_comp]
                have hid : (Matrix.mulVecLin m⁻¹.1).comp (Matrix.mulVecLin m.1) = LinearMap.id :=
                  LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]
                rw [hid, Submodule.map_id]
              rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨by conv_lhs => rw [← h1]; rw [hcomp],
                  by conv_lhs => rw [← h2]; rw [hcomp]⟩
              · exact Or.inr ⟨by conv_lhs => rw [← h2]; rw [hcomp],
                  by conv_lhs => rw [← h1]; rw [hcomp]⟩ }
        have hmap_scalar (a : Fˣ) (W : Submodule F (Fin 2 → F)) :
            Submodule.map (Matrix.mulVecLin (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1) W =
              W := by
          ext w
          simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [scalar_mulVec_eq]
            exact W.smul_mem (a : F) hu
          · intro hw
            refine ⟨((a⁻¹ : Fˣ) : F) • w, W.smul_mem _ hw, ?_⟩
            rw [scalar_mulVec_eq, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              one_smul]
        have hLM : L ≤ M := by
          intro z hzL
          obtain ⟨a, rfl⟩ := mem_center_GL2_iff_scalar.mp (hLZ hzL)
          exact Or.inl ⟨hmap_scalar a V₁, hmap_scalar a V₂⟩
        have hHM : H ≤ M := hsup ▸ sup_le hLM (hPz ▸ hperm)
        exact (isPrimitiveGL2Subgroup_iff.mp hprim).2
          (isImprimitiveGL2Subgroup_iff.mpr
            ⟨(isPrimitiveGL2Subgroup_iff.mp hprim).1, V₁, V₂, hdim1, hdim2, hcompl,
              fun m hm ↦ hHM hm⟩)
      · have hPnotS : ¬ P ≤ S := fun hPS ↦
          hPcyc ((MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hPS).symm).mpr inferInstance)
        let P₀ := P ⊓ S
        obtain ⟨-, hidx2⟩ := index_subgroup_of_mem_coset_le_normal hPN
          (nonSplitTorus_normal_in_normalizer F E) (relIndex_nonSplitTorus_normalizer F E) hPnotS
        have hcardP₀ : Nat.card P₀ = 2 := by
          have hm := (P₀.subgroupOf P).card_mul_index
          have hidx' : (P₀.subgroupOf P).index = 2 := hidx2
          have hcard' : Nat.card ↥(P₀.subgroupOf P) = Nat.card P₀ :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : P₀ ≤ P)).toEquiv
          rw [hidx', hcard', hk] at hm
          omega
        obtain ⟨_, _, hU₂_uniq⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard hcardS_even
        have hP₀_eq : P₀ = Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) :=
          by
          have heq_sub : P₀.subgroupOf S =
              Subgroup.zpowers (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ),
                hneg_mem⟩ : S) := by
            refine (hU₂_uniq _ ?_).trans (hU₂_uniq _ ?_).symm
            · change Nat.card ↥(P₀.subgroupOf S) = 2
              rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : P₀ ≤ S)).toEquiv,
                hcardP₀]
            · change Nat.card ↥(Subgroup.zpowers
                (⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ), hneg_mem⟩ : S)) = 2
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord_neg]
          have hle_P₀S : P₀ ≤ S := inf_le_right
          rw [← Subgroup.map_subgroupOf_eq_of_le hle_P₀S, heq_sub, MonoidHom.map_zpowers]
          rfl
        have hP₀Z : P₀ ≤ Subgroup.center (GL (Fin 2) F) := by
          rw [hP₀_eq, Subgroup.zpowers_le]
          exact TauCeti.scalar_mem_center (-1 : Fˣ)
        obtain ⟨u, huP, hu_notS⟩ : ∃ u ∈ P, u ∉ S := by
          by_contra hall
          push Not at hall
          exact hPnotS hall
        have hu_ord : orderOf u = 2 := by
          have hdvd4 : orderOf u ∣ 2 ^ 2 := by
            have h : orderOf (⟨u, huP⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
            simpa [Subgroup.orderOf_mk, hk] using h
          have hne1 : orderOf u ≠ 1 :=
            mt orderOf_eq_one_iff.mp fun h ↦ hu_notS (h ▸ S.one_mem)
          have hne4 : orderOf u ≠ 4 := by
            intro h4
            apply hPcyc
            refine ⟨⟨⟨u, huP⟩, fun y ↦ ?_⟩⟩
            have hcy : Subgroup.zpowers (⟨u, huP⟩ : P) = ⊤ := by
              apply Subgroup.eq_top_of_card_eq
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, h4, hk]
            exact Subgroup.mem_zpowers_iff.mp (hcy ▸ Subgroup.mem_top y)
          obtain ⟨j, hj, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4
          interval_cases j <;> simp_all
        have hu_sq : u ^ 2 = 1 := by
          have h := pow_orderOf_eq_one u
          rwa [hu_ord] at h
        have hP_sup : P₀ ⊔ Subgroup.zpowers u = P := by
          have hle : P₀ ⊔ Subgroup.zpowers u ≤ P :=
            sup_le inf_le_left (Subgroup.zpowers_le.mpr huP)
          have hlt : P₀ < P₀ ⊔ Subgroup.zpowers u := by
            refine lt_of_le_of_ne le_sup_left fun h ↦ ?_
            have hmem : u ∈ P₀ :=
              h ▸ (le_sup_right : Subgroup.zpowers u ≤ P₀ ⊔ Subgroup.zpowers u)
                (Subgroup.mem_zpowers u)
            exact hu_notS hmem.2
          have hidx_dvd : ((P₀ ⊔ Subgroup.zpowers u).subgroupOf P).index ∣ 2 :=
            calc ((P₀ ⊔ Subgroup.zpowers u).subgroupOf P).index
                ∣ (P₀.subgroupOf P).index :=
                  Subgroup.index_dvd_of_le (Subgroup.subgroupOf_mono P le_sup_left)
              _ = 2 := hidx2
          rcases (Nat.dvd_prime Nat.prime_two).mp hidx_dvd with h1 | h2
          · have htop : ((P₀ ⊔ Subgroup.zpowers u).subgroupOf P) = ⊤ := Subgroup.index_eq_one.mp h1
            rw [← Subgroup.map_subgroupOf_eq_of_le hle, htop, Subgroup.map_top,
              Subgroup.range_subtype]
          · exfalso
            have hcard_sup : Nat.card ↥(P₀ ⊔ Subgroup.zpowers u) = Nat.card P₀ := by
              have hm1 := ((P₀ ⊔ Subgroup.zpowers u).subgroupOf P).card_mul_index
              have hm2 := (P₀.subgroupOf P).card_mul_index
              have hidx' : (P₀.subgroupOf P).index = 2 := hidx2
              have hc1 : Nat.card ↥((P₀ ⊔ Subgroup.zpowers u).subgroupOf P) =
                  Nat.card ↥(P₀ ⊔ Subgroup.zpowers u) :=
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
              have hc2 : Nat.card ↥(P₀.subgroupOf P) = Nat.card P₀ :=
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : P₀ ≤ P)).toEquiv
              rw [h2, hc1] at hm1
              rw [hidx', hc2] at hm2
              omega
            exact hlt.ne (Subgroup.eq_of_le_of_card_ge (le_sup_left : P₀ ≤ _) hcard_sup.le)
        have hLP₀Z : L ⊔ P₀ ≤ Subgroup.center (GL (Fin 2) F) := sup_le hLZ hP₀Z
        have hsupZ : (L ⊔ P₀) ⊔ Subgroup.zpowers u = H := by
          rw [sup_assoc, hP_sup, hsup]
        exact hred_of_le_center_sup hLP₀Z hu_sq hsupZ
  · intro hndvd
    refine isPrimitiveGL2Subgroup_iff.mpr ⟨?_, ?_⟩
    · intro hred
      have _ : IsCyclic L :=
        (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hLS).symm).mpr inferInstance
      obtain ⟨⟨l, hlL⟩, hl_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L)
      have hlo : orderOf l = Nat.card L := (Subgroup.orderOf_mk (H := L) l hlL).symm.trans hl_ord
      obtain ⟨x, hx⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp (hLS hlL)
      have hx_nf : (x : E) ∉ Set.range (algebraMap F E) := by
        rintro ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; exact x.ne_zero (by rw [← hc, map_zero])
        let cu := Units.mk0 c hc0
        have hxu : x = Units.map (algebraMap F E : F →* E) cu := Units.ext hc.symm
        have hcu_pow : cu ^ (Nat.card F - 1) = 1 := by
          have hc_units : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
          rw [← hc_units]
          exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard cu)
        have hx_pow : x ^ (Nat.card F - 1) = 1 := by rw [hxu, ← map_pow, hcu_pow, map_one]
        have hl_pow : l ^ (Nat.card F - 1) = 1 := by rw [← hx, ← map_pow, hx_pow, map_one]
        exact hndvd (hlo ▸ orderOf_dvd_iff_pow_eq_one.mpr hl_pow)
      obtain ⟨C, hC⟩ :=
        (Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff_exists_conj_upperTriangular H).mp hred
      have hmemB : C⁻¹ * TauCeti.GL2NonSplitTorusHom F E x * C ∈ TauCeti.GL2Borel F := by
        rw [TauCeti.GL2Borel.mem_iff, ← Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff,
          hx]
        exact hC l ((hsup ▸ le_sup_left) hlL)
      exact absurd (by simpa using hmemB) (TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel hx_nf C⁻¹)
    · intro himp
      obtain ⟨C, hCM⟩ := exists_conj_le_monomialSubgroup_of_isImprimitive himp
      let L' := MulAut.conj C • L
      have hL'M : L' ≤ monomialSubgroup F :=
        (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (hsup ▸ le_sup_left)).trans hCM
      have hL'D : L' ≤ TauCeti.diagonalTorus F 2 := by
        intro y hy
        by_contra hyD
        have hnot_odd : ¬ Odd (Nat.card L') := by
          have hyM : y ∈ monomialSubgroup F := hL'M hy
          have _ := diagonalTorus_normal_in_monomialSubgroup F
          let q : monomialSubgroup F →* (monomialSubgroup F ⧸
              (TauCeti.diagonalTorus F 2).subgroupOf (monomialSubgroup F)) :=
            QuotientGroup.mk' _
          have hqy_ne : q ⟨y, hyM⟩ ≠ 1 := by
            intro h1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
            exact hyD h1
          have hord_q2 : orderOf (q ⟨y, hyM⟩) ∣ 2 := by
            have hd := orderOf_dvd_natCard (q ⟨y, hyM⟩)
            rwa [← Subgroup.index_eq_card, relIndex_diagonalTorus_monomialSubgroup] at hd
          have hord_q_eq2 : orderOf (q ⟨y, hyM⟩) = 2 :=
            ((Nat.dvd_prime Nat.prime_two).mp hord_q2).resolve_left
              (mt orderOf_eq_one_iff.mp hqy_ne)
          have h2_dvd_y : 2 ∣ orderOf y := by
            have hd : orderOf (q ⟨y, hyM⟩) ∣ orderOf (⟨y, hyM⟩ : monomialSubgroup F) :=
              orderOf_map_dvd q ⟨y, hyM⟩
            simpa [hord_q_eq2, Subgroup.orderOf_mk] using hd
          have hy_dvd_L' : orderOf y ∣ Nat.card L' := by
            simpa [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨y, hy⟩ : L')
          have h2_dvd_L' : 2 ∣ Nat.card L' := h2_dvd_y.trans hy_dvd_L'
          exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2_dvd_L'))
        have hcard_eq : Nat.card L' = Nat.card L :=
          (Nat.card_congr ((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
            (MulAut.conj C)).subgroupMap L).toEquiv).symm
        exact hnot_odd (hcard_eq ▸ hLodd)
      apply hndvd
      have _ : IsCyclic L :=
        (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hLS).symm).mpr inferInstance
      obtain ⟨⟨l, hlL⟩, hl_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L)
      have hlo : orderOf l = Nat.card L := (Subgroup.orderOf_mk (H := L) l hlL).symm.trans hl_ord
      have hcl_mem : MulAut.conj C l ∈ L' :=
        Subgroup.smul_mem_pointwise_smul l (MulAut.conj C) L hlL
      obtain ⟨d₁, d₂, hd⟩ := mem_diagonalTorus_iff_exists_dia.mp (hL'D hcl_mem)
      have hd₁_pow : d₁ ^ (Nat.card F - 1) = 1 := by
        rw [← Nat.card_units]
        exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard d₁)
      have hd₂_pow : d₂ ^ (Nat.card F - 1) = 1 := by
        rw [← Nat.card_units]
        exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard d₂)
      have hcl_pow : (MulAut.conj C l) ^ (Nat.card F - 1) = 1 := by
        rw [hd, dia_pow, hd₁_pow, hd₂_pow, dia_one_one]
      have hl_pow : l ^ (Nat.card F - 1) = 1 := by
        apply (MulAut.conj C).injective
        rw [map_pow, map_one, hcl_pow]
      exact hlo ▸ orderOf_dvd_iff_pow_eq_one.mpr hl_pow

/-- **Literal Counterexample to `main.tex:439`**:
Over $\mathbb{F}_5$ (`ZMod 5`, $q = 5, m = 12$), $12 \mid 5^2 - 1 = 24$ and $12 \nmid 5 - 1 = 4$.
Taking a generator $h$ of $S(2, 5)$ and an element $g_4 \in S(2, 5) b$ of order $4$, the subgroup
$H_0 = \langle h^8 \rangle \sqcup \langle g_4 \rangle \le N(2, 5)$ is a genuine primitive
cube-free $5'$-subgroup of order $12$ not in $S(2, 5)$ with Sylow $2$-subgroup
$P = \langle g_4 \rangle$. Yet forming $\langle h^{(5^2 - 1)/12} \rangle \sqcup P$ yields a
subgroup of order $24 \ne 12$. -/
theorem primitive_rep_non_split_literal_counterexample :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 5) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 5) E)
      (h : GL (Fin 2) (ZMod 5)) (H₀ P : Subgroup (GL (Fin 2) (ZMod 5))),
      h ∈ TauCeti.GL2NonSplitTorus (ZMod 5) E ∧
      orderOf h = Nat.card (ZMod 5) ^ 2 - 1 ∧
      12 ∣ Nat.card (ZMod 5) ^ 2 - 1 ∧ ¬ (12 ∣ Nat.card (ZMod 5) - 1) ∧
      H₀ ≤ nonSplitTorusNormalizer (ZMod 5) E ∧
      ¬ H₀ ≤ TauCeti.GL2NonSplitTorus (ZMod 5) E ∧
      IsPrimitiveGL2Subgroup H₀ ∧ Nat.card H₀ = 12 ∧
      Nat.Cubefree 12 ∧ (ringChar (ZMod 5)).Coprime 12 ∧
      P ≤ H₀ ∧ IsPGroup 2 P ∧ Nat.card P = 2 ^ ((12 : ℕ).factorization 2) ∧
      Nat.card ↥(Subgroup.zpowers (h ^ ((Nat.card (ZMod 5) ^ 2 - 1) / 12)) ⊔ P) = 24 ∧
      Nat.card ↥(Subgroup.zpowers (h ^ ((Nat.card (ZMod 5) ^ 2 - 1) / 12)) ⊔ P) ≠ 12 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 5)
  have _ : Finite E := nonSplitExtension_finite (ZMod 5) E
  let S := TauCeti.GL2NonSplitTorus (ZMod 5) E
  have _ : Finite S := nonSplitTorus_finite (ZMod 5) E
  have _ : IsCyclic S := nonSplitTorus_isCyclic (ZMod 5) E
  have hcardS : Nat.card S = 24 := by
    rw [TauCeti.GL2NonSplitTorus.natCard_eq, Nat.card_zmod]
    norm_num
  obtain ⟨⟨h, hhS⟩, hh_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  have hho : orderOf h = 24 := by simpa [Subgroup.orderOf_mk, hcardS] using hh_ord
  have hho_q : orderOf h = Nat.card (ZMod 5) ^ 2 - 1 := by
    rw [hho, Nat.card_zmod]
    norm_num
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective (ZMod 5) E (-1 : (ZMod 5)ˣ)
  have hnorm_x : TauCeti.Algebra.normUnits (ZMod 5) x = -1 := by
    ext
    rw [TauCeti.Algebra.coe_normUnits]
    simpa [Units.ext_iff] using hx
  let g₄ : GL (Fin 2) (ZMod 5) :=
    TauCeti.GL2NonSplitTorusHom (ZMod 5) E x * nonSplitTorusFrob (ZMod 5) E
  have hg₄N : g₄ ∈ nonSplitTorusNormalizer (ZMod 5) E :=
    mem_nonSplitTorusNormalizer_iff.mpr (Or.inr (by
      rw [mul_assoc, nonSplitTorusFrob_mul_self, mul_one]
      exact TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨x, rfl⟩))
  have hg₄_notS : g₄ ∉ S := by
    intro hgS
    have hb : nonSplitTorusFrob (ZMod 5) E ∈ S := by
      have heq : nonSplitTorusFrob (ZMod 5) E =
          (TauCeti.GL2NonSplitTorusHom (ZMod 5) E x)⁻¹ * g₄ := by
        dsimp only [g₄]
        group
      rw [heq]
      exact S.mul_mem (S.inv_mem (TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨x, rfl⟩)) hgS
    exact nonSplitTorusFrob_notMem_nonSplitTorus hb
  have hg₄_sq : g₄ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 5)ˣ) := by
    rw [← hnorm_x]
    exact nonSplitCoset_sq x
  have hg₄_pow4 : g₄ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hg₄_sq, ← map_pow]
    simp
  have hg₄_sq_ne : g₄ ^ 2 ≠ 1 := by
    rw [hg₄_sq]
    intro h1
    exact zmod5_neg_one_ne_one (scalar_fin_two_inj (h1.trans (map_one _).symm))
  have hg₄_ord : orderOf g₄ = 4 := by
    have hdvd4 : orderOf g₄ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hg₄_pow4
    have hndvd2 : ¬ orderOf g₄ ∣ 2 := fun h ↦ hg₄_sq_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf g₄ := (isOfFinOrder_of_finite g₄).orderOf_pos
    have hle4 : orderOf g₄ ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases ho : orderOf g₄ <;> simp_all
  let P := Subgroup.zpowers g₄
  have hPN : P ≤ nonSplitTorusNormalizer (ZMod 5) E := Subgroup.zpowers_le.mpr hg₄N
  have hcardP : Nat.card P = 4 := by rw [Nat.card_zpowers, hg₄_ord]
  have hP2 : IsPGroup 2 P := IsPGroup.iff_card.mpr ⟨2, hcardP⟩
  let L₀ := Subgroup.zpowers (h ^ 8)
  have hL₀S : L₀ ≤ S := Subgroup.zpowers_le.mpr (S.pow_mem hhS 8)
  have hcardL₀ : Nat.card L₀ = 3 := by
    rw [Nat.card_zpowers, orderOf_pow, hho]
    norm_num
  let H₀ := L₀ ⊔ P
  have hH₀N : H₀ ≤ nonSplitTorusNormalizer (ZMod 5) E :=
    sup_le (hL₀S.trans (nonSplitTorus_le_normalizer (ZMod 5) E)) hPN
  have hL₀_norm : (L₀.subgroupOf H₀).Normal := normal_subgroup_of_le_nonSplitTorus hL₀S hPN
  have hdisj₀ : Disjoint L₀ P :=
    disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos (by rw [hcardL₀, hcardP]; decide)
  have hcardH₀ : Nat.card H₀ = 12 := by
    rw [natCard_mul_normal_disjoint_sup le_sup_right hL₀_norm hdisj₀ rfl, hcardL₀, hcardP]
  have hH₀_notS : ¬ H₀ ≤ S :=
    fun hle ↦ hg₄_notS (hle (le_sup_right (a := L₀) (b := P) (Subgroup.mem_zpowers g₄)))
  have hcube12 : Nat.Cubefree 12 := by
    rw [Nat.cubefree_iff]
    intro p hp hp3
    have hle := Nat.le_of_dvd (by decide) hp3
    rcases hp.two_le.eq_or_lt with rfl | hgt
    · norm_num at hp3
    · have : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hgt 3
      omega
  have hcop12 : (ringChar (ZMod 5)).Coprime 12 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hprimH₀ : IsPrimitiveGL2Subgroup H₀ := by
    rw [isPrimitiveGL2Subgroup_iff_not_dvd_sub_one_of_le_nonSplitTorusNormalizer
      hH₀N (hcardH₀ ▸ hcube12) hL₀S hL₀_norm le_sup_right hP2 (by rw [hcardL₀]; decide) hdisj₀ rfl]
    rw [hcardL₀, Nat.card_zmod]
    decide
  let L' := Subgroup.zpowers (h ^ ((Nat.card (ZMod 5) ^ 2 - 1) / 12))
  have hk2 : (Nat.card (ZMod 5) ^ 2 - 1) / 12 = 2 := by
    rw [Nat.card_zmod]
    norm_num
  have hL'S : L' ≤ S := Subgroup.zpowers_le.mpr (S.pow_mem hhS _)
  have hcardL' : Nat.card L' = 12 := by
    rw [Nat.card_zpowers, hk2, orderOf_pow, hho]
    norm_num
  have hL'_norm : (L'.subgroupOf (L' ⊔ P)).Normal := normal_subgroup_of_le_nonSplitTorus hL'S hPN
  have hgsq_mem_S : g₄ ^ 2 ∈ S := by
    rw [hg₄_sq]
    exact TauCeti.GL2NonSplitTorus.scalar_mem (-1 : (ZMod 5)ˣ)
  have hgsq_ord : orderOf (g₄ ^ 2) = 2 := by
    rw [orderOf_pow, hg₄_ord]
    norm_num
  have hgsq_mem_L' : g₄ ^ 2 ∈ L' := by
    have hL'2_le : Subgroup.zpowers (⟨g₄ ^ 2, hgsq_mem_S⟩ : S) ≤ L'.subgroupOf S := by
      rw [IsCyclic.subgroup_le_iff_natCard_dvd, Nat.card_zpowers, Subgroup.orderOf_mk, hgsq_ord,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL'S).toEquiv, hcardL']
      decide
    exact Subgroup.mem_subgroupOf.mp (hL'2_le (Subgroup.mem_zpowers _))
  have hinf_card : Nat.card ↥(L' ⊓ P) = 2 := by
    have h2_le : Subgroup.zpowers (g₄ ^ 2) ≤ L' ⊓ P :=
      le_inf (Subgroup.zpowers_le.mpr hgsq_mem_L')
        (Subgroup.zpowers_le.mpr (P.pow_mem (Subgroup.mem_zpowers g₄) 2))
    have hc2 : Nat.card ↥(Subgroup.zpowers (g₄ ^ 2)) = 2 := by rw [Nat.card_zpowers, hgsq_ord]
    have h2_dvd : 2 ∣ Nat.card ↥(L' ⊓ P) := by
      have hd := Subgroup.card_dvd_of_le h2_le
      rwa [hc2] at hd
    have hdvd4 : Nat.card ↥(L' ⊓ P) ∣ 4 := by
      rw [← hcardP]
      exact Subgroup.card_dvd_of_le inf_le_right
    have hne4 : Nat.card ↥(L' ⊓ P) ≠ 4 := by
      intro h4
      have heq : L' ⊓ P = P := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h4, hcardP])
      have hgP : g₄ ∈ L' ⊓ P := heq.symm ▸ (Subgroup.mem_zpowers g₄ : g₄ ∈ P)
      exact hg₄_notS (hL'S hgP.1)
    have hpos : 0 < Nat.card ↥(L' ⊓ P) := Nat.card_pos
    have hle4 : Nat.card ↥(L' ⊓ P) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases hc : Nat.card ↥(L' ⊓ P) <;> simp_all
  have hcard_L'P : Nat.card ↥(L' ⊔ P) = 24 := by
    have hm := natCard_sup_mul_inf_of_normal hL'_norm
    rw [hinf_card, hcardL', hcardP] at hm
    omega
  have hfact12 : (12 : ℕ).factorization 2 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  refine ⟨E, inferInstance, inferInstance, inferInstance, h, H₀, P, hhS, hho_q, ?_, ?_, hH₀N,
    hH₀_notS, hprimH₀, hcardH₀, hcube12, hcop12, le_sup_right, hP2, ?_, hcard_L'P,
    by rw [hcard_L'P]; decide⟩
  · rw [Nat.card_zmod]; norm_num
  · rw [Nat.card_zmod]; norm_num
  · rw [hcardP, hfact12]; norm_num

/-- **Section 5 (`main.tex:439`, cyclic case)**:
For a generator $h$ of $S(2, q)$ and a cube-free $p'$-divisor $m \mid q^2 - 1$ whose odd part
$m_{\mathrm{odd}} = m / 2^{v_2(m)}$ does not divide $q - 1$, the cyclic subgroup
$H = \langle h^{(q^2 - 1) / m} \rangle \le S(2, q)$ has order $m$ and is primitive. -/
theorem primitive_rep_non_split_torus_construct {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {h : GL (Fin 2) F}
    (hhS : h ∈ TauCeti.GL2NonSplitTorus F E) (hh_ord : orderOf h = Nat.card F ^ 2 - 1)
    {m : ℕ} (hm_pos : 0 < m) (hm_dvd : m ∣ Nat.card F ^ 2 - 1) (hcube : Nat.Cubefree m)
    (hcop : (ringChar F).Coprime m)
    (hndvd : ¬ (m / 2 ^ (m.factorization 2) ∣ Nat.card F - 1)) :
    let H := Subgroup.zpowers (h ^ ((Nat.card F ^ 2 - 1) / m))
    H ≤ TauCeti.GL2NonSplitTorus F E ∧ H ≤ nonSplitTorusNormalizer F E ∧
      Nat.card H = m ∧ IsCyclic H ∧ Nat.Cubefree (Nat.card H) ∧
      (ringChar F).Coprime (Nat.card H) ∧ IsPrimitiveGL2Subgroup H := by
  let S := TauCeti.GL2NonSplitTorus F E
  let H := Subgroup.zpowers (h ^ ((Nat.card F ^ 2 - 1) / m))
  have hHS : H ≤ S := Subgroup.zpowers_le.mpr (S.pow_mem hhS _)
  have hHN : H ≤ nonSplitTorusNormalizer F E := hHS.trans (nonSplitTorus_le_normalizer F E)
  have hq_pos : 0 < Nat.card F ^ 2 - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Finite.one_lt_card (by decide))
  have hcardH : Nat.card H = m := card_zpowers_pow_div hm_pos hq_pos hm_dvd hh_ord
  have hH_cyc : IsCyclic H := inferInstance
  obtain ⟨L, P, hLS, hLnorm, hPH, hP2, hPcard, hLodd, hdisj, hsup, _⟩ :=
    nonSplitNormalizer_sylow_decomp hHN
  have hcard_LP : Nat.card L * Nat.card P = m :=
    (natCard_mul_normal_disjoint_sup hPH hLnorm hdisj hsup).symm.trans hcardH
  have hPcard_m : Nat.card P = 2 ^ m.factorization 2 := by rw [← hcardH, hPcard]
  have hLcard_eq : Nat.card L = m / 2 ^ m.factorization 2 := by
    conv_rhs => lhs; rw [← hcard_LP, hPcard_m]
    rw [Nat.mul_div_cancel _ (pow_pos (by decide : 0 < 2) _)]
  have hprim : IsPrimitiveGL2Subgroup H := by
    rw [isPrimitiveGL2Subgroup_iff_not_dvd_sub_one_of_le_nonSplitTorusNormalizer
      hHN (hcardH ▸ hcube) hLS hLnorm hPH hP2 hLodd hdisj hsup]
    rwa [hLcard_eq]
  exact ⟨hHS, hHN, hcardH, hH_cyc, by rw [hcardH]; exact hcube,
    by rw [hcardH]; exact hcop, hprim⟩

/-- **Section 5 (`main.tex:439`, repaired non-cyclic construction)**:
For a generator $h$ of $S(2, q)$, an odd cube-free $p'$-divisor $m_{\mathrm{odd}} \mid q^2 - 1$
with $m_{\mathrm{odd}} \nmid q - 1$, and a cube-free $p'$-subgroup $P \le N(2, q)$ which is a
$2$-group not contained in $S(2, q)$, the subgroup
$H = \langle h^{(q^2 - 1) / m_{\mathrm{odd}}} \rangle \sqcup P \le N(2, q)$ is a non-cyclic
primitive cube-free $p'$-subgroup of order $m_{\mathrm{odd}} \cdot |P|$. -/
theorem primitive_rep_non_split_construct {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {h : GL (Fin 2) F}
    (hhS : h ∈ TauCeti.GL2NonSplitTorus F E) (hh_ord : orderOf h = Nat.card F ^ 2 - 1)
    {m_odd : ℕ} (hm_odd : Odd m_odd) (hm_dvd : m_odd ∣ Nat.card F ^ 2 - 1)
    (hndvd : ¬ (m_odd ∣ Nat.card F - 1)) (hcube_m : Nat.Cubefree m_odd)
    {P : Subgroup (GL (Fin 2) F)} (hPN : P ≤ nonSplitTorusNormalizer F E)
    (hP2 : IsPGroup 2 P) (hPnotS : ¬ P ≤ TauCeti.GL2NonSplitTorus F E)
    (hcube_P : Nat.Cubefree (Nat.card P)) (hcop_P : (ringChar F).Coprime (Nat.card P)) :
    let L := Subgroup.zpowers (h ^ ((Nat.card F ^ 2 - 1) / m_odd))
    let H := L ⊔ P
    L ≤ TauCeti.GL2NonSplitTorus F E ∧ Nat.card L = m_odd ∧
      H ≤ nonSplitTorusNormalizer F E ∧ (L.subgroupOf H).Normal ∧ Disjoint L P ∧
      Nat.card H = m_odd * Nat.card P ∧ Nat.Cubefree (Nat.card H) ∧
      (ringChar F).Coprime (Nat.card H) ∧ ¬ H ≤ TauCeti.GL2NonSplitTorus F E ∧
      ¬ IsCyclic H ∧ IsPrimitiveGL2Subgroup H := by
  let S := TauCeti.GL2NonSplitTorus F E
  let L := Subgroup.zpowers (h ^ ((Nat.card F ^ 2 - 1) / m_odd))
  let H := L ⊔ P
  have hm_pos : 0 < m_odd := hcube_m.ne_zero.bot_lt
  have hLS : L ≤ S := Subgroup.zpowers_le.mpr (S.pow_mem hhS _)
  have hq_pos : 0 < Nat.card F ^ 2 - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Finite.one_lt_card (by decide))
  have hcardL : Nat.card L = m_odd := card_zpowers_pow_div hm_pos hq_pos hm_dvd hh_ord
  have hHN : H ≤ nonSplitTorusNormalizer F E :=
    sup_le (hLS.trans (nonSplitTorus_le_normalizer F E)) hPN
  have hLnorm : (L.subgroupOf H).Normal := normal_subgroup_of_le_nonSplitTorus hLS hPN
  obtain ⟨k, hk⟩ := hP2.exists_card_eq
  have hcop_LP : (Nat.card L).Coprime (Nat.card P) := by
    rw [hcardL, hk]
    exact hm_odd.coprime_two_right.pow_right k
  have hdisj : Disjoint L P := disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos hcop_LP
  have hcardH : Nat.card H = m_odd * Nat.card P := by
    rw [natCard_mul_normal_disjoint_sup le_sup_right hLnorm hdisj rfl, hcardL]
  have hcubeH : Nat.Cubefree (Nat.card H) := by
    rw [hcardH]
    exact cubefree_mul_of_coprime hcube_m hcube_P (hcardL ▸ hcop_LP)
  have hcop_m : (ringChar F).Coprime m_odd := by
    rw [← hcardL]
    exact coprime_ringChar_of_le_nonSplitTorus hLS
  have hcopH : (ringChar F).Coprime (Nat.card H) := by
    rw [hcardH]
    exact hcop_m.mul_right hcop_P
  have hHnotS : ¬ H ≤ S := fun hHS ↦ hPnotS (le_sup_right.trans hHS)
  have hprim : IsPrimitiveGL2Subgroup H := by
    rw [isPrimitiveGL2Subgroup_iff_not_dvd_sub_one_of_le_nonSplitTorusNormalizer
      hHN hcubeH hLS hLnorm le_sup_right hP2 (hcardL ▸ hm_odd) hdisj rfl]
    rwa [hcardL]
  have hHnotCyc : ¬ IsCyclic H := fun hcyc ↦
    hHnotS ((isCyclic_iff_le_nonSplitTorus_of_isPrimitive hHN hprim).mp hcyc)
  exact ⟨hLS, hcardL, hHN, hLnorm, hdisj, hcardH, hcubeH, hcopH, hHnotS, hHnotCyc, hprim⟩

/-- **Section 5 (`main.tex:439`, Sylow $2$-subgroup generators in $N(2, q)$)**:
The normalizer $N(2, q)$ contains the cyclic order-$2$ subgroup $P_2 = \langle b \rangle \not\le
S(2, q)$; whenever $q$ is odd, it also contains a cyclic order-$4$ subgroup
$P_4 = \langle \mathrm{hom}(x) b \rangle \not\le S(2, q)$ (with $N_{E/F}(x) = -1$) and an
elementary abelian order-$4$ subgroup $P_{2,2} = \langle -I \rangle \sqcup \langle b \rangle
\not\le S(2, q)$. -/
theorem exists_sylow_two_witness_in_nonSplitTorusNormalizer {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    (let P₂ := Subgroup.zpowers (nonSplitTorusFrob F E)
    P₂ ≤ nonSplitTorusNormalizer F E ∧ ¬ P₂ ≤ TauCeti.GL2NonSplitTorus F E ∧
      IsCyclic P₂ ∧ IsPGroup 2 P₂ ∧ Nat.card P₂ = 2 ∧ Nat.Cubefree (Nat.card P₂)) ∧
    (Odd (Nat.card F) →
      ∃ x : Eˣ, TauCeti.Algebra.normUnits F x = -1 ∧
        let P₄ := Subgroup.zpowers (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E)
        let P₂₂ := Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)) ⊔
          Subgroup.zpowers (nonSplitTorusFrob F E)
        P₄ ≤ nonSplitTorusNormalizer F E ∧ ¬ P₄ ≤ TauCeti.GL2NonSplitTorus F E ∧
          IsCyclic P₄ ∧ IsPGroup 2 P₄ ∧ Nat.card P₄ = 4 ∧
          Nat.Cubefree (Nat.card P₄) ∧ (ringChar F).Coprime (Nat.card P₄) ∧
        P₂₂ ≤ nonSplitTorusNormalizer F E ∧ ¬ P₂₂ ≤ TauCeti.GL2NonSplitTorus F E ∧
          ¬ IsCyclic P₂₂ ∧ IsPGroup 2 P₂₂ ∧ Nat.card P₂₂ = 4 ∧
          Nat.Cubefree (Nat.card P₂₂) ∧ (ringChar F).Coprime (Nat.card P₂₂)) := by
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm
  let S := TauCeti.GL2NonSplitTorus F E
  let b := nonSplitTorusFrob F E
  let P₂ := Subgroup.zpowers b
  have hb_ord : orderOf b = 2 := by
    refine orderOf_eq_prime (by rw [sq]; exact nonSplitTorusFrob_mul_self F E) fun h1 ↦ ?_
    exact nonSplitTorusFrob_notMem_nonSplitTorus (h1 ▸ S.one_mem)
  have hP₂N : P₂ ≤ nonSplitTorusNormalizer F E :=
    Subgroup.zpowers_le.mpr (nonSplitTorusFrob_mem_normalizer F E)
  have hP₂notS : ¬ P₂ ≤ S := fun hle ↦
    nonSplitTorusFrob_notMem_nonSplitTorus (hle (Subgroup.mem_zpowers b))
  have hcardP₂ : Nat.card P₂ = 2 := by rw [Nat.card_zpowers, hb_ord]
  have hP₂_pg : IsPGroup 2 P₂ := IsPGroup.iff_card.mpr ⟨1, by rw [hcardP₂, pow_one]⟩
  have hcube₂ : Nat.Cubefree (Nat.card P₂) := by
    rw [hcardP₂]
    exact cubefree_of_dvd_four (by decide) (by decide)
  refine ⟨⟨hP₂N, hP₂notS, inferInstance, hP₂_pg, hcardP₂, hcube₂⟩, fun hq_odd ↦ ?_⟩
  have hchar_ne2 : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hq_odd
  have hcop4 : (ringChar F).Coprime 4 := by
    have hp := CharP.char_is_prime F (ringChar F)
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hchar_ne2).pow_right 2
  have hneg_ne : (-1 : Fˣ) ≠ 1 := neg_one_ne_one_of_odd_card hq_odd
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective F E (-1 : Fˣ)
  have hnorm_x : TauCeti.Algebra.normUnits F x = -1 := by
    ext
    rw [TauCeti.Algebra.coe_normUnits]
    simpa [Units.ext_iff] using hx
  let g₄ := TauCeti.GL2NonSplitTorusHom F E x * b
  let P₄ := Subgroup.zpowers g₄
  have hg₄N : g₄ ∈ nonSplitTorusNormalizer F E :=
    mem_nonSplitTorusNormalizer_iff.mpr (Or.inr (by
      change g₄ * b ∈ S
      dsimp only [g₄, b]
      rw [mul_assoc, nonSplitTorusFrob_mul_self, mul_one]
      exact TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨x, rfl⟩))
  have hg₄_notS : g₄ ∉ S := by
    intro hgS
    have hb : b ∈ S := by
      have heq : b = (TauCeti.GL2NonSplitTorusHom F E x)⁻¹ * g₄ := by dsimp only [g₄]; group
      rw [heq]
      exact S.mul_mem (S.inv_mem (TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨x, rfl⟩)) hgS
    exact nonSplitTorusFrob_notMem_nonSplitTorus hb
  have hg₄_sq : g₄ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := by
    rw [← hnorm_x]
    exact nonSplitCoset_sq x
  have hg₄_pow4 : g₄ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hg₄_sq, ← map_pow]
    simp
  have hg₄_sq_ne : g₄ ^ 2 ≠ 1 := by
    rw [hg₄_sq]
    intro h1
    exact hneg_ne (scalar_fin_two_inj (h1.trans (map_one _).symm))
  have hg₄_ord : orderOf g₄ = 4 := by
    have hdvd4 : orderOf g₄ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hg₄_pow4
    have hndvd2 : ¬ orderOf g₄ ∣ 2 := fun h ↦ hg₄_sq_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf g₄ := (isOfFinOrder_of_finite g₄).orderOf_pos
    have hle4 : orderOf g₄ ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases ho : orderOf g₄ <;> simp_all
  have hP₄N : P₄ ≤ nonSplitTorusNormalizer F E := Subgroup.zpowers_le.mpr hg₄N
  have hP₄notS : ¬ P₄ ≤ S := fun hle ↦ hg₄_notS (hle (Subgroup.mem_zpowers g₄))
  have hcardP₄ : Nat.card P₄ = 4 := by rw [Nat.card_zpowers, hg₄_ord]
  have hP₄_pg : IsPGroup 2 P₄ := IsPGroup.iff_card.mpr ⟨2, hcardP₄⟩
  have hcube₄ : Nat.Cubefree (Nat.card P₄) := by
    rw [hcardP₄]
    exact cubefree_of_dvd_four (by decide) dvd_rfl
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)
  let Z₂ := Subgroup.zpowers s
  let P₂₂ := Z₂ ⊔ P₂
  have hsS : s ∈ S := TauCeti.GL2NonSplitTorus.scalar_mem (-1 : Fˣ)
  have hs_ord : orderOf s = 2 := by
    refine orderOf_eq_prime (by rw [← map_pow, neg_one_sq, map_one]) fun h1 ↦ ?_
    exact hneg_ne (scalar_fin_two_inj (h1.trans (map_one _).symm))
  have hZ₂S : Z₂ ≤ S := Subgroup.zpowers_le.mpr hsS
  have hZ₂N : Z₂ ≤ nonSplitTorusNormalizer F E := hZ₂S.trans (nonSplitTorus_le_normalizer F E)
  have hP₂₂N : P₂₂ ≤ nonSplitTorusNormalizer F E := sup_le hZ₂N hP₂N
  have hP₂₂notS : ¬ P₂₂ ≤ S := fun hle ↦ hP₂notS (le_sup_right.trans hle)
  have hZ₂_norm : (Z₂.subgroupOf P₂₂).Normal := normal_subgroup_of_le_nonSplitTorus hZ₂S hP₂N
  have hdisj : Disjoint Z₂ P₂ := by
    rw [disjoint_iff, eq_bot_iff]
    intro y ⟨hyZ, hyP⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyP
    have hsq_b : b ^ (2 : ℤ) = 1 := by
      rw [zpow_two, ← sq]
      have h := pow_orderOf_eq_one b
      rwa [hb_ord] at h
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : b ^ (k + k) = 1 := by rw [← two_mul, _root_.zpow_mul, hsq_b, _root_.one_zpow]
      exact h1 ▸ Subgroup.mem_bot.mpr rfl
    · have hb1 : b ^ (2 * k + 1) = b := by
        rw [_root_.zpow_add, _root_.zpow_mul, hsq_b, _root_.one_zpow, one_mul, zpow_one]
      rw [hb1] at hyZ
      exact absurd (hZ₂S hyZ) nonSplitTorusFrob_notMem_nonSplitTorus
  have hcardP₂₂ : Nat.card P₂₂ = 4 := by
    rw [natCard_mul_normal_disjoint_sup le_sup_right hZ₂_norm hdisj rfl, Nat.card_zpowers, hs_ord,
      hcardP₂]
  have hP₂₂_pg : IsPGroup 2 P₂₂ := IsPGroup.iff_card.mpr ⟨2, hcardP₂₂⟩
  have hcube₂₂ : Nat.Cubefree (Nat.card P₂₂) := by
    rw [hcardP₂₂]
    exact cubefree_of_dvd_four (by decide) dvd_rfl
  have hP₂₂_sq1 : ∀ y ∈ P₂₂, y ^ 2 = 1 := by
    have hZ₂_cent : Z₂ ≤ Subgroup.center (GL (Fin 2) F) :=
      Subgroup.zpowers_le.mpr (TauCeti.scalar_mem_center (-1 : Fˣ))
    have hP₂_comm : IsMulCommutative P₂ := inferInstance
    have hP₂₂_comm : ∀ u v : GL (Fin 2) F, u ∈ P₂₂ → v ∈ P₂₂ → Commute u v := by
      have _ := hZ₂_norm
      have htop : (Z₂.subgroupOf P₂₂) ⊔ (P₂.subgroupOf P₂₂) = ⊤ := by
        rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top,
          Subgroup.range_subtype, Subgroup.map_subgroupOf_eq_of_le (le_sup_left : Z₂ ≤ P₂₂),
          Subgroup.map_subgroupOf_eq_of_le (le_sup_right : P₂ ≤ P₂₂)]
      have hsplit (w : GL (Fin 2) F) (hw : w ∈ P₂₂) :
          ∃ z ∈ Z₂, ∃ p ∈ P₂, w = z * p := by
        have hmul : (⟨w, hw⟩ : P₂₂) ∈
            ((Z₂.subgroupOf P₂₂ : Set P₂₂) * (P₂.subgroupOf P₂₂ : Set P₂₂)) := by
          rw [← Subgroup.normal_mul (Z₂.subgroupOf P₂₂) (P₂.subgroupOf P₂₂), htop]
          exact Subgroup.mem_top _
        obtain ⟨z, hz, p, hp, hzp⟩ := Set.mem_mul.mp hmul
        exact ⟨z.1, Subgroup.mem_subgroupOf.mp hz, p.1, Subgroup.mem_subgroupOf.mp hp,
          (congrArg Subtype.val hzp).symm⟩
      intro u v hu hv
      obtain ⟨z₁, hz₁, p₁, hp₁, rfl⟩ := hsplit u hu
      obtain ⟨z₂, hz₂, p₂, hp₂, rfl⟩ := hsplit v hv
      have hc12 : p₁ * p₂ = p₂ * p₁ :=
        congrArg Subtype.val (mul_comm' (⟨p₁, hp₁⟩ : P₂) ⟨p₂, hp₂⟩)
      have hz1g (g : GL (Fin 2) F) : z₁ * g = g * z₁ :=
        (Subgroup.mem_center_iff.mp (hZ₂_cent hz₁) g).symm
      have hz2g (g : GL (Fin 2) F) : z₂ * g = g * z₂ :=
        (Subgroup.mem_center_iff.mp (hZ₂_cent hz₂) g).symm
      change (z₁ * p₁) * (z₂ * p₂) = (z₂ * p₂) * (z₁ * p₁)
      calc z₁ * p₁ * (z₂ * p₂)
          = z₁ * (p₁ * z₂) * p₂ := by group
        _ = z₁ * (z₂ * p₁) * p₂ := by rw [← hz2g p₁]
        _ = z₂ * (z₁ * (p₁ * p₂)) := by
            calc z₁ * (z₂ * p₁) * p₂ = (z₁ * z₂) * (p₁ * p₂) := by group
              _ = (z₂ * z₁) * (p₁ * p₂) := by rw [hz1g z₂]
              _ = z₂ * (z₁ * (p₁ * p₂)) := by group
        _ = z₂ * (z₁ * (p₂ * p₁)) := by rw [hc12]
        _ = z₂ * p₂ * (z₁ * p₁) := by
            calc z₂ * (z₁ * (p₂ * p₁)) = z₂ * ((z₁ * p₂) * p₁) := by group
              _ = z₂ * ((p₂ * z₁) * p₁) := by rw [hz1g p₂]
              _ = z₂ * p₂ * (z₁ * p₁) := by group
    let Ksq : Subgroup (GL (Fin 2) F) :=
      { carrier := { y | y ∈ P₂₂ ∧ y ^ 2 = 1 }
        one_mem' := ⟨P₂₂.one_mem, one_pow 2⟩
        mul_mem' := fun {u v} ⟨huP, hu2⟩ ⟨hvP, hv2⟩ ↦
          ⟨P₂₂.mul_mem huP hvP,
            ((hP₂₂_comm u v huP hvP).mul_pow 2).trans (by rw [hu2, hv2, mul_one])⟩
        inv_mem' := fun {u} ⟨huP, hu2⟩ ↦ ⟨P₂₂.inv_mem huP, by rw [inv_pow, hu2, inv_one]⟩ }
    have hZ₂_le : Z₂ ≤ Ksq := Subgroup.zpowers_le.mpr
      ⟨le_sup_left (a := Z₂) (b := P₂) (Subgroup.mem_zpowers s),
        by have h := pow_orderOf_eq_one s; rwa [hs_ord] at h⟩
    have hP₂_le : P₂ ≤ Ksq := Subgroup.zpowers_le.mpr
      ⟨le_sup_right (a := Z₂) (b := P₂) (Subgroup.mem_zpowers b),
        by have h := pow_orderOf_eq_one b; rwa [hb_ord] at h⟩
    intro y hy
    exact (sup_le hZ₂_le hP₂_le hy).2
  have hP₂₂_notCyc : ¬ IsCyclic P₂₂ := by
    intro hcyc
    obtain ⟨⟨w, hwP⟩, hw_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P₂₂)
    have ho4 : orderOf w = 4 := by simpa [Subgroup.orderOf_mk, hcardP₂₂] using hw_ord
    have hw2 : w ^ 2 = 1 := hP₂₂_sq1 w hwP
    have hdvd : 4 ∣ 2 := ho4 ▸ orderOf_dvd_iff_pow_eq_one.mpr hw2
    omega
  exact ⟨x, hnorm_x, hP₄N, hP₄notS, inferInstance, hP₄_pg, hcardP₄, hcube₄, hcardP₄ ▸ hcop4,
    hP₂₂N, hP₂₂notS, hP₂₂_notCyc, hP₂₂_pg, hcardP₂₂, hcube₂₂, hcardP₂₂ ▸ hcop4⟩

end PrimitiveRepresentatives

end Papers.arxiv_2409_08571
