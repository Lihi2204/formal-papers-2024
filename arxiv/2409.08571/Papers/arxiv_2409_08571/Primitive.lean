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
public import Papers.arxiv_2409_08571.Structure

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Primitive Cube-Free Solvable $p'$-Subgroups of $\mathrm{GL}(2, q)$

This module formalizes Section 4 (`prmtve_sbgrps`) and Theorem 3 (`Conjgcy_clases_of_prmtve_sbgrps`)
of Kumar–Venkataraman (`arXiv:2409.08571`) under standard Lean axioms:

- Every pair of elements of order $s \in \{2, 4\}$ in the non-split coset $S(2, q) b$ is
  conjugate by an element of $S(2, q)$ (and hence of $N(2, q)$).
- A concrete counterexample over $\mathbb{F}_5$ (`ZMod 5`, $m = 6$) disproving the literal
  `"imprimitive subgroups"` wording of Theorem `\ref{Conjgcy_clases_of_prmtve_sbgrps}`.
- The repaired Theorem 3: for every cube-free primitive $p'$-subgroup $H \le N(2, q)$ of order
  $m$, the primitive conjugacy-class count satisfies $N_{\mathrm{pr}}(m, H) = 1$.
- Concrete non-vacuity witnesses inhabiting elements of orders $2$ and $4$ in $S(2, q) b$ and both
  cyclic and non-cyclic primitive cube-free $p'$-subgroups of $N(2, q)$.

## Main declarations

- `elmts_of_ordr_2_and_4_in_N`, `elmts_of_ordr_2_and_4_in_N_normalizer`: single conjugacy class in
  $N(2, q)$ (via $S(2, q)$) for elements of order $2$ or $4$ in $S(2, q) b$.
- `conjgcy_clases_of_prmtve_sbgrps_literal_counterexample`: disproof of `"imprimitive subgroups"`
  in `main.tex:261` via a primitive subgroup of $N(2, 5)$ of order $6$ with $N_{\mathrm{imp}}(6, H)
  = 0 \ne 1$.
- `conjgcy_clases_of_prmtve_sbgrps`: repaired Theorem 3 proving $N_{\mathrm{pr}}(m, H) = 1$.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, lines 260--262 and 368--395):
  Theorem `\label{Conjgcy_clases_of_prmtve_sbgrps}` and Lemma `\label{elmts_of_ordr_2_and_4_in_N}`.

## Formalization Notes

- `main.tex:261` literally writes `"conjugacy classes of imprimitive subgroups"` instead of
  `"conjugacy classes of primitive subgroups"` in defining $N_{\mathrm{pr}}(m, H)$. Both the
  literal counterexample (`conjgcy_clases_of_prmtve_sbgrps_literal_counterexample`) and the repaired
  theorem (`conjgcy_clases_of_prmtve_sbgrps`) are formalized here.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Elements of orders $2$ and $4$ in $S(2, q) b$ (`elmts_of_ordr_2_and_4_in_N`) -/

section NonSplitCosetConjugacy

private lemma scalar_fin_two_injective {F : Type*} [Field F] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : Fˣ → GL (Fin 2) F) := by
  intro a b h
  have h00 := congrArg (fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
  ext
  simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using h00

private lemma normUnits_eq_one_of_orderOf_two {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {x : Eˣ}
    (ho : orderOf (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E) = 2) :
    TauCeti.Algebra.normUnits F x = 1 := by
  have hsq : (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E) ^ 2 = 1 := by
    simpa [ho] using pow_orderOf_eq_one (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E)
  rw [nonSplitCoset_sq] at hsq
  exact scalar_fin_two_injective (hsq.trans (map_one _).symm)

private lemma normUnits_eq_neg_one_of_orderOf_four {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {x : Eˣ}
    (ho : orderOf (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E) = 4) :
    TauCeti.Algebra.normUnits F x = -1 := by
  let g := TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E
  have hg4 : g ^ 4 = 1 := ho ▸ pow_orderOf_eq_one g
  have hg2_ne : g ^ 2 ≠ 1 := by
    intro h
    have hdvd : 4 ∣ 2 := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr h
    omega
  have hsq : g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (TauCeti.Algebra.normUnits F x) :=
    nonSplitCoset_sq x
  have hc_sq : (TauCeti.Algebra.normUnits F x) ^ 2 = 1 := by
    apply scalar_fin_two_injective
    rw [map_pow, ← hsq, ← pow_mul, show 2 * 2 = 4 by norm_num, hg4, map_one]
  have hc_ne : TauCeti.Algebra.normUnits F x ≠ 1 := by
    intro h1
    apply hg2_ne
    rw [hsq, h1, map_one]
  have hval_sq : ((TauCeti.Algebra.normUnits F x : Fˣ) : F) ^ 2 = 1 := by
    simpa using congrArg (fun u : Fˣ ↦ (u : F)) hc_sq
  have hval_ne : ((TauCeti.Algebra.normUnits F x : Fˣ) : F) ≠ 1 :=
    fun h ↦ hc_ne (Units.ext h)
  have hprod : (((TauCeti.Algebra.normUnits F x : Fˣ) : F) - 1) *
      (((TauCeti.Algebra.normUnits F x : Fˣ) : F) + 1) = 0 := by
    linear_combination hval_sq
  have hplus : ((TauCeti.Algebra.normUnits F x : Fˣ) : F) + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hval_ne)
  exact Units.ext (eq_neg_of_add_eq_zero_left hplus)

/-- Any two elements of order $s \in \{2, 4\}$ in the non-split coset $S(2, q) b$ are conjugate
by an element of the non-split torus $S(2, q)$. -/
theorem elmts_of_ordr_2_and_4_in_N {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {g h : GL (Fin 2) F}
    (hg : inNonSplitCoset (F := F) (E := E) g)
    (hh : inNonSplitCoset (F := F) (E := E) h)
    {s : ℕ} (hs : s = 2 ∨ s = 4) (hog : orderOf g = s) (hoh : orderOf h = s) :
    ∃ d ∈ TauCeti.GL2NonSplitTorus F E, d * g * d⁻¹ = h := by
  obtain ⟨x, rfl⟩ := inNonSplitCoset_iff_exists_hom.mp hg
  obtain ⟨y, rfl⟩ := inNonSplitCoset_iff_exists_hom.mp hh
  have hnorm_eq : TauCeti.Algebra.normUnits F x = TauCeti.Algebra.normUnits F y := by
    rcases hs with rfl | rfl
    · rw [normUnits_eq_one_of_orderOf_two hog, normUnits_eq_one_of_orderOf_two hoh]
    · rw [normUnits_eq_neg_one_of_orderOf_four hog, normUnits_eq_neg_one_of_orderOf_four hoh]
  have hnorm_yx : TauCeti.Algebra.normUnits F (y * x⁻¹) = 1 := by
    rw [map_mul, map_inv, hnorm_eq, mul_inv_cancel]
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm
  have hnorm1 : Algebra.norm F ((y * x⁻¹ : Eˣ) : E) = 1 := by
    rw [← TauCeti.Algebra.coe_normUnits, hnorm_yx, Units.val_one]
  obtain ⟨z, hz⟩ := (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one
    (K := F) ((y * x⁻¹ : Eˣ) : E)).mp hnorm1
  have hzu : z ^ (Nat.card F - 1) = y * x⁻¹ := by
    apply Units.ext
    simpa using hz
  have hq1 : Nat.card F - 1 + 1 = Nat.card F :=
    Nat.sub_add_cancel (Nat.one_le_of_lt (Finite.one_lt_card (α := F)))
  have hpow_z : z ^ Nat.card F = (y * x⁻¹) * z := by
    rw [← hq1, pow_succ, hzu]
  have hunit : z⁻¹ * x * z ^ Nat.card F = y := by
    rw [hpow_z]
    calc z⁻¹ * x * (y * x⁻¹ * z)
        = (z⁻¹ * z) * (x * x⁻¹) * y := by ac_rfl
      _ = y := by simp
  refine ⟨TauCeti.GL2NonSplitTorusHom F E z⁻¹,
    TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨z⁻¹, rfl⟩, ?_⟩
  have hbz : nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E z =
      TauCeti.GL2NonSplitTorusHom F E (z ^ Nat.card F) * nonSplitTorusFrob F E := by
    calc nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E z
        = (nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E z *
            nonSplitTorusFrob F E) * nonSplitTorusFrob F E := by
          rw [mul_assoc, mul_assoc, nonSplitTorusFrob_mul_self, mul_one]
      _ = TauCeti.GL2NonSplitTorusHom F E (z ^ Nat.card F) * nonSplitTorusFrob F E := by
          rw [nonSplitTorusFrob_conj_hom]
  calc TauCeti.GL2NonSplitTorusHom F E z⁻¹ *
          (TauCeti.GL2NonSplitTorusHom F E x * nonSplitTorusFrob F E) *
          (TauCeti.GL2NonSplitTorusHom F E z⁻¹)⁻¹
      = TauCeti.GL2NonSplitTorusHom F E z⁻¹ * TauCeti.GL2NonSplitTorusHom F E x *
          (nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E z) := by
        rw [← map_inv, inv_inv]
        group
    _ = TauCeti.GL2NonSplitTorusHom F E z⁻¹ * TauCeti.GL2NonSplitTorusHom F E x *
          (TauCeti.GL2NonSplitTorusHom F E (z ^ Nat.card F) * nonSplitTorusFrob F E) := by
        rw [hbz]
    _ = TauCeti.GL2NonSplitTorusHom F E (z⁻¹ * x * z ^ Nat.card F) * nonSplitTorusFrob F E := by
        simp only [map_mul, mul_assoc]
    _ = TauCeti.GL2NonSplitTorusHom F E y * nonSplitTorusFrob F E := by
        rw [hunit]

/-- Any two elements of order $s \in \{2, 4\}$ in the non-split coset $S(2, q) b$ are conjugate
in the normalizer $N(2, q)$. -/
theorem elmts_of_ordr_2_and_4_in_N_normalizer {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {g h : GL (Fin 2) F}
    (hg : inNonSplitCoset (F := F) (E := E) g)
    (hh : inNonSplitCoset (F := F) (E := E) h)
    {s : ℕ} (hs : s = 2 ∨ s = 4) (hog : orderOf g = s) (hoh : orderOf h = s) :
    ∃ n ∈ nonSplitTorusNormalizer F E, n * g * n⁻¹ = h := by
  obtain ⟨d, hd, hconj⟩ := elmts_of_ordr_2_and_4_in_N hg hh hs hog hoh
  exact ⟨d, nonSplitTorus_le_normalizer F E hd, hconj⟩

end NonSplitCosetConjugacy

/-! ### Literal Counterexample to `main.tex:261` (`"imprimitive subgroups"`) -/

section LiteralCounterexample

/-- Literal disproof of the `"imprimitive subgroups"` wording in
`main.tex` (`Theorem \ref{Conjgcy_clases_of_prmtve_sbgrps}`,
lines 260--262): over $\mathbb{F}_5$, there exists a primitive subgroup $H \le N(2, 5)$ of
cube-free $5'$-order $6$ satisfying $N_{\mathrm{imp}}(6, H) = 0 \ne 1$. -/
theorem conjgcy_clases_of_prmtve_sbgrps_literal_counterexample :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 5) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 5) E) (H : Subgroup (GL (Fin 2) (ZMod 5))),
      H ≤ nonSplitTorusNormalizer (ZMod 5) E ∧ IsPrimitiveGL2Subgroup H ∧
      Nat.card H = 6 ∧ Nat.Cubefree 6 ∧ (ringChar (ZMod 5)).Coprime 6 ∧
      numImpClasses (ZMod 5) 6 H = 0 ∧ numImpClasses (ZMod 5) 6 H ≠ 1 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 5)
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → ZMod 5) (TauCeti.nonSplitTorusBasis (ZMod 5) E).equivFun.toEquiv.symm
  let S := TauCeti.GL2NonSplitTorus (ZMod 5) E
  have _ : Finite S :=
    Finite.of_equiv Eˣ (TauCeti.GL2NonSplitTorus.unitsEquiv (F := ZMod 5) (E := E)).toEquiv
  have _ : IsCyclic S :=
    (MulEquiv.isCyclic
      (TauCeti.GL2NonSplitTorus.unitsEquiv (F := ZMod 5) (E := E)).symm).mpr inferInstance
  have hcardS : Nat.card S = 24 := by
    rw [TauCeti.GL2NonSplitTorus.natCard_eq, Nat.card_zmod]
    norm_num
  obtain ⟨H₀, hcardH₀, -⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard
    (G := S) (by rw [hcardS]; norm_num : 6 ∣ Nat.card S)
  let H : Subgroup (GL (Fin 2) (ZMod 5)) := H₀.map S.subtype
  have hHS : H ≤ S := Subgroup.map_subtype_le H₀
  have hHN : H ≤ nonSplitTorusNormalizer (ZMod 5) E :=
    hHS.trans (nonSplitTorus_le_normalizer (ZMod 5) E)
  have hcardH : Nat.card H = 6 := by
    rw [← hcardH₀]
    exact (Nat.card_congr (H₀.equivMapOfInjective S.subtype S.subtype_injective).toEquiv).symm
  have hirrH : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup H := by
    have _ : IsCyclic H :=
      (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hHS).symm).mpr inferInstance
    obtain ⟨⟨g, hgH⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hg_ord6 : orderOf g = 6 := by simpa [Subgroup.orderOf_mk, hcardH] using hg_ord
    obtain ⟨x, hx⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp (hHS hgH)
    have hx_nf : (x : E) ∉ Set.range (algebraMap (ZMod 5) E) := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact x.ne_zero (by rw [← hc, map_zero])
      let cu := Units.mk0 c hc0
      have hxu : x = Units.map (algebraMap (ZMod 5) E : ZMod 5 →* E) cu := Units.ext hc.symm
      have hcu4 : cu ^ 4 = 1 := by
        have hcu_card : Nat.card (ZMod 5)ˣ = 4 := by rw [Nat.card_units, Nat.card_zmod]
        rw [← hcu_card]
        exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard cu)
      have hx4 : x ^ 4 = 1 := by rw [hxu, ← map_pow, hcu4, map_one]
      have hg4 : g ^ 4 = 1 := by rw [← hx, ← map_pow, hx4, map_one]
      have hdvd : 6 ∣ 4 := hg_ord6 ▸ orderOf_dvd_iff_pow_eq_one.mpr hg4
      omega
    intro hred
    obtain ⟨C, hC⟩ :=
      (Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff_exists_conj_upperTriangular H).mp hred
    have hmemB :
        C⁻¹ * TauCeti.GL2NonSplitTorusHom (ZMod 5) E x * C ∈ TauCeti.GL2Borel (ZMod 5) := by
      rw [TauCeti.GL2Borel.mem_iff, ← Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff,
        hx]
      exact hC g hgH
    exact absurd (by simpa using hmemB) (TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel hx_nf C⁻¹)
  have hno_imp : ∀ K : Subgroup (GL (Fin 2) (ZMod 5)),
      IsImprimitiveGL2Subgroup K → Nat.card K = 6 → False := by
    intro K hKimp hKcard
    obtain ⟨C, hCM⟩ := exists_conj_le_monomialSubgroup_of_isImprimitive hKimp
    have hcard_eq : Nat.card ↥(MulAut.conj C • K) = 6 := by
      rw [← hKcard]
      exact (Nat.card_congr ((MulDistribMulAction.toMulEquiv (GL (Fin 2) (ZMod 5))
        (MulAut.conj C)).subgroupMap K).toEquiv).symm
    have hdvd : 6 ∣ Nat.card (monomialSubgroup (ZMod 5)) :=
      hcard_eq ▸ Subgroup.card_dvd_of_le hCM
    rw [natCard_monomialSubgroup, Nat.card_zmod] at hdvd
    omega
  have hprimH : IsPrimitiveGL2Subgroup H :=
    isPrimitiveGL2Subgroup_iff.mpr ⟨hirrH, fun h ↦ hno_imp H h hcardH⟩
  have hcube6 : Nat.Cubefree 6 := by
    rw [Nat.cubefree_iff]
    intro p hp hp3
    have hle := Nat.le_of_dvd (by decide) hp3
    have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hcop6 : (ringChar (ZMod 5)).Coprime 6 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hnum0 : numImpClasses (ZMod 5) 6 H = 0 := by
    rw [numImpClasses_def]
    exact numConjClasses_eq_zero_of_isEmpty fun K hKimp hKcard _ ↦ hno_imp K hKimp hKcard
  exact ⟨E, inferInstance, inferInstance, inferInstance, H, hHN, hprimH, hcardH, hcube6, hcop6,
    hnum0, by rw [hnum0]; decide⟩

end LiteralCounterexample

/-! ### Repaired Theorem 3 (`conjgcy_clases_of_prmtve_sbgrps`, `main.tex:260-262`) -/

section RepairedTheorem3

private lemma mulAut_conj_smul_eq_self_of_le_nonSplitTorus {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.GL2NonSplitTorus F E) {K : Subgroup (GL (Fin 2) F)}
    (hKS : K ≤ TauCeti.GL2NonSplitTorus F E) :
    MulAut.conj d • K = K := by
  have hcomm_fwd : ∀ x ∈ K, d * x * d⁻¹ = x := by
    intro x hxK
    have hm := mul_comm' (⟨d, hd⟩ : TauCeti.GL2NonSplitTorus F E) ⟨x, hKS hxK⟩
    have hval : d * x = x * d := congrArg Subtype.val hm
    rw [hval, mul_assoc, mul_inv_cancel, mul_one]
  have hcomm_inv : ∀ x ∈ K, d⁻¹ * x * d = x := by
    intro x hxK
    have hd_inv : d⁻¹ ∈ TauCeti.GL2NonSplitTorus F E := (TauCeti.GL2NonSplitTorus F E).inv_mem hd
    have hm := mul_comm' (⟨d⁻¹, hd_inv⟩ : TauCeti.GL2NonSplitTorus F E) ⟨x, hKS hxK⟩
    have hval : d⁻¹ * x = x * d⁻¹ := congrArg Subtype.val hm
    rw [hval, mul_assoc, inv_mul_cancel, mul_one]
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]
  constructor
  · intro hgK
    have h := hcomm_fwd (d⁻¹ * g * d) hgK
    have hconj : d * (d⁻¹ * g * d) * d⁻¹ = g := by group
    rw [hconj] at h
    exact h.symm ▸ hgK
  · intro hgK
    rwa [hcomm_inv g hgK]

private lemma mulAut_conj_smul_eq_map {G : Type*} [Group G] (d : G) (A : Subgroup G) :
    MulAut.conj d • A = A.map (MulAut.conj d : G →* G) := by
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map]
  constructor
  · intro hg
    refine ⟨(MulAut.conj d)⁻¹ • g, hg, ?_⟩
    change MulAut.conj d ((MulAut.conj d)⁻¹ • g) = g
    rw [← MulAut.smul_def, smul_inv_smul]
  · rintro ⟨x, hx, rfl⟩
    change (MulAut.conj d)⁻¹ • MulAut.conj d x ∈ A
    rwa [← MulAut.smul_def, inv_smul_smul]

private lemma mulAut_conj_smul_sup {G : Type*} [Group G] (d : G) (A B : Subgroup G) :
    MulAut.conj d • (A ⊔ B) = (MulAut.conj d • A) ⊔ (MulAut.conj d • B) := by
  rw [mulAut_conj_smul_eq_map, mulAut_conj_smul_eq_map, mulAut_conj_smul_eq_map, Subgroup.map_sup]

private lemma mulAut_conj_smul_zpowers {G : Type*} [Group G] (d u : G) :
    MulAut.conj d • Subgroup.zpowers u = Subgroup.zpowers (d * u * d⁻¹) := by
  rw [mulAut_conj_smul_eq_map, MonoidHom.map_zpowers]
  rfl

private lemma natCard_mul_eq_of_normal_disjoint_sup {G : Type*} [Group G]
    {H L P : Subgroup G} (hLH : L ≤ H) (hPH : P ≤ H) (hnorm : (L.subgroupOf H).Normal)
    (hdisj : Disjoint L P) (hsup : L ⊔ P = H) :
    Nat.card L * Nat.card P = Nat.card H := by
  let Lh : Subgroup H := L.subgroupOf H
  let Ph : Subgroup H := P.subgroupOf H
  let φ : Ph →* H ⧸ Lh := (QuotientGroup.mk' Lh).comp Ph.subtype
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨x, hxH⟩, hxP⟩ hx1
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx1
    have hbot : x ∈ L ⊓ P := ⟨hx1, Subgroup.mem_subgroupOf.mp hxP⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hbot
    exact Subtype.ext (Subtype.ext hbot)
  have hsup_top : Lh ⊔ Ph = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype,
      Subgroup.map_subgroupOf_eq_of_le hLH, Subgroup.map_subgroupOf_eq_of_le hPH, hsup]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Lh q
    have hx_top : x ∈ Lh ⊔ Ph := hsup_top ▸ Subgroup.mem_top x
    have hx_mul : x ∈ (Lh : Set H) * (Ph : Set H) := by
      rwa [← Subgroup.normal_mul Lh Ph]
    obtain ⟨l, hl, p, hp, rfl⟩ := Set.mem_mul.mp hx_mul
    refine ⟨⟨p, hp⟩, ?_⟩
    change QuotientGroup.mk' Lh p = QuotientGroup.mk' Lh (l * p)
    have hl1 : QuotientGroup.mk' Lh l = 1 := (QuotientGroup.eq_one_iff _).mpr hl
    rw [map_mul, hl1, one_mul]
  have heq_card : Nat.card P = Nat.card (H ⧸ Lh) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv]
    exact Nat.card_congr (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).toEquiv
  rw [heq_card, ← Subgroup.index_eq_card,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLH).toEquiv, Lh.card_mul_index]

private lemma eq_of_le_nonSplitTorus_of_card_eq {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {A B : Subgroup (GL (Fin 2) F)}
    (hAS : A ≤ TauCeti.GL2NonSplitTorus F E) (hBS : B ≤ TauCeti.GL2NonSplitTorus F E)
    (hAB : Nat.card A = Nat.card B) :
    A = B := by
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm
  have _ : Finite (TauCeti.GL2NonSplitTorus F E) :=
    Finite.of_equiv Eˣ (TauCeti.GL2NonSplitTorus.unitsEquiv (F := F) (E := E)).toEquiv
  have _ : IsCyclic (TauCeti.GL2NonSplitTorus F E) :=
    (MulEquiv.isCyclic (TauCeti.GL2NonSplitTorus.unitsEquiv (F := F) (E := E)).symm).mpr
      inferInstance
  let As := A.subgroupOf (TauCeti.GL2NonSplitTorus F E)
  let Bs := B.subgroupOf (TauCeti.GL2NonSplitTorus F E)
  have hcard : Nat.card As = Nat.card Bs := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAS).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBS).toEquiv, hAB]
  obtain ⟨_, _, huniq⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard
    (G := TauCeti.GL2NonSplitTorus F E) As.card_subgroup_dvd_card
  have hsub_eq : A.subgroupOf (TauCeti.GL2NonSplitTorus F E) =
      B.subgroupOf (TauCeti.GL2NonSplitTorus F E) :=
    (huniq As rfl).trans (huniq Bs hcard.symm).symm
  rw [← Subgroup.map_subgroupOf_eq_of_le hAS, ← Subgroup.map_subgroupOf_eq_of_le hBS, hsub_eq]

private lemma mulEquiv_sylow_two_of_mulEquiv {G : Type*} [Group G] {H H₁ P P₁ : Subgroup G}
    [Finite H₁] (e : H ≃* H₁) (hPH : P ≤ H) (hP₁H₁ : P₁ ≤ H₁)
    (hP : Nat.card P = 2 ^ (Nat.card H).factorization 2)
    (hP₁ : Nat.card P₁ = 2 ^ (Nat.card H₁).factorization 2) :
    Nonempty (P ≃* P₁) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardH : Nat.card H = Nat.card H₁ := Nat.card_congr e.toEquiv
  let Q : Subgroup H₁ := (P.subgroupOf H).map e.toMonoidHom
  have hcardQ : Nat.card Q = 2 ^ (Nat.card H₁).factorization 2 := by
    have heQ : P.subgroupOf H ≃* Q :=
      (P.subgroupOf H).equivMapOfInjective e.toMonoidHom e.injective
    rw [← Nat.card_congr heQ.toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv, hP, hcardH]
  have hcardP₁' : Nat.card (P₁.subgroupOf H₁) = 2 ^ (Nat.card H₁).factorization 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₁H₁).toEquiv, hP₁]
  let S₁ : Sylow 2 H₁ := Sylow.ofCard Q hcardQ
  let S₂ : Sylow 2 H₁ := Sylow.ofCard (P₁.subgroupOf H₁) hcardP₁'
  let eS : S₁ ≃* S₂ := Sylow.equiv S₁ S₂
  let eP : P ≃* P.subgroupOf H := (Subgroup.subgroupOfEquivOfLe hPH).symm
  let eQ : P.subgroupOf H ≃* S₁ := (P.subgroupOf H).equivMapOfInjective e.toMonoidHom e.injective
  let eP₁ : S₂ ≃* P₁ := Subgroup.subgroupOfEquivOfLe hP₁H₁
  exact ⟨eP.trans (eQ.trans (eS.trans eP₁))⟩

private lemma exists_generator_notMem_nonSplitTorus_of_isCyclic {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {P : Subgroup (GL (Fin 2) F)} (hPN : P ≤ nonSplitTorusNormalizer F E)
    (hPnotS : ¬ P ≤ TauCeti.GL2NonSplitTorus F E) (hPcyc : IsCyclic P) {s : ℕ}
    (hs : Nat.card P = s) :
    ∃ u : GL (Fin 2) F, inNonSplitCoset (F := F) (E := E) u ∧ orderOf u = s ∧
      P = Subgroup.zpowers u := by
  obtain ⟨⟨u, huP⟩, hu_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have hu_ord_s : orderOf u = s := by simpa [Subgroup.orderOf_mk, hs] using hu_ord
  have hP_zpow : P = Subgroup.zpowers u := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr huP)
    rw [Nat.card_zpowers, hu_ord_s, hs]
  have hu_notS : u ∉ TauCeti.GL2NonSplitTorus F E := fun huS ↦
    hPnotS (hP_zpow ▸ Subgroup.zpowers_le.mpr huS)
  have hu_coset : inNonSplitCoset (F := F) (E := E) u :=
    inNonSplitCoset_iff.mpr ((mem_nonSplitTorusNormalizer_iff.mp (hPN huP)).resolve_left hu_notS)
  exact ⟨u, hu_coset, hu_ord_s, hP_zpow⟩

private lemma klein_four_sylow_decomp {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {P : Subgroup (GL (Fin 2) F)}
    (hPN : P ≤ nonSplitTorusNormalizer F E) (hPnotS : ¬ P ≤ TauCeti.GL2NonSplitTorus F E)
    (hPnotCyc : ¬ IsCyclic P) (hP4 : Nat.card P = 4) :
    Nat.card ↥(P ⊓ TauCeti.GL2NonSplitTorus F E) = 2 ∧
      ∃ u : GL (Fin 2) F, inNonSplitCoset (F := F) (E := E) u ∧ orderOf u = 2 ∧
        P = (P ⊓ TauCeti.GL2NonSplitTorus F E) ⊔ Subgroup.zpowers u := by
  let S := TauCeti.GL2NonSplitTorus F E
  obtain ⟨-, hidx2⟩ := index_subgroup_of_mem_coset_le_normal hPN
    (nonSplitTorus_normal_in_normalizer F E) (relIndex_nonSplitTorus_normalizer F E) hPnotS
  have hcard_inf : Nat.card ↥(P ⊓ S) = 2 := by
    have hmul := ((P ⊓ S).subgroupOf P).card_mul_index
    rw [hidx2, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : P ⊓ S ≤ P)).toEquiv,
      hP4] at hmul
    omega
  have hu_ex : ∃ u ∈ P, u ∉ S := by
    by_contra hnone
    push Not at hnone
    exact hPnotS hnone
  obtain ⟨u, huP, hu_notS⟩ := hu_ex
  have hu_ord : orderOf u = 2 := by
    have hdvd4 : orderOf u ∣ 2 ^ 2 := by
      have h : orderOf (⟨u, huP⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_mk, hP4] using h
    have hne1 : orderOf u ≠ 1 :=
      mt orderOf_eq_one_iff.mp (fun h ↦ hu_notS (h ▸ S.one_mem))
    have hne4 : orderOf u ≠ 4 := by
      intro h4
      apply hPnotCyc
      refine ⟨⟨⟨u, huP⟩, fun y ↦ ?_⟩⟩
      have hcy : Subgroup.zpowers (⟨u, huP⟩ : P) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, h4, hP4]
      exact Subgroup.mem_zpowers_iff.mp (hcy ▸ Subgroup.mem_top y)
    obtain ⟨j, hj, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4
    interval_cases j <;> simp_all
  have hu_coset : inNonSplitCoset (F := F) (E := E) u :=
    inNonSplitCoset_iff.mpr ((mem_nonSplitTorusNormalizer_iff.mp (hPN huP)).resolve_left hu_notS)
  have hsup : (P ⊓ S) ⊔ Subgroup.zpowers u = P := by
    have hle : (P ⊓ S) ⊔ Subgroup.zpowers u ≤ P :=
      sup_le inf_le_left (Subgroup.zpowers_le.mpr huP)
    have hlt : P ⊓ S < (P ⊓ S) ⊔ Subgroup.zpowers u := by
      refine lt_of_le_of_ne le_sup_left fun h ↦ ?_
      have hmem : u ∈ P ⊓ S :=
        h ▸ (le_sup_right : Subgroup.zpowers u ≤ (P ⊓ S) ⊔ Subgroup.zpowers u)
          (Subgroup.mem_zpowers u)
      exact hu_notS hmem.2
    have hidx_dvd : (((P ⊓ S) ⊔ Subgroup.zpowers u).subgroupOf P).index ∣ 2 :=
      calc (((P ⊓ S) ⊔ Subgroup.zpowers u).subgroupOf P).index
          ∣ ((P ⊓ S).subgroupOf P).index :=
            Subgroup.index_dvd_of_le (Subgroup.subgroupOf_mono P le_sup_left)
        _ = 2 := hidx2
    rcases (Nat.dvd_prime Nat.prime_two).mp hidx_dvd with h1 | h2
    · have htop : ((P ⊓ S) ⊔ Subgroup.zpowers u).subgroupOf P = ⊤ := Subgroup.index_eq_one.mp h1
      rw [← Subgroup.map_subgroupOf_eq_of_le hle, htop, Subgroup.map_top, Subgroup.range_subtype]
    · exfalso
      have hcard_sup : Nat.card ↥((P ⊓ S) ⊔ Subgroup.zpowers u) = Nat.card ↥(P ⊓ S) := by
        have hm1 := (((P ⊓ S) ⊔ Subgroup.zpowers u).subgroupOf P).card_mul_index
        have hm2 := ((P ⊓ S).subgroupOf P).card_mul_index
        rw [h2] at hm1
        rw [hidx2] at hm2
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hm1
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : P ⊓ S ≤ P)).toEquiv] at hm2
        omega
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge (le_sup_left : P ⊓ S ≤ _) hcard_sup.le)
  exact ⟨hcard_inf, u, hu_coset, hu_ord, hsup.symm⟩

private lemma conj_sylow_two_in_nonSplitTorus {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {P P₁ : Subgroup (GL (Fin 2) F)}
    (hPN : P ≤ nonSplitTorusNormalizer F E) (hP₁N : P₁ ≤ nonSplitTorusNormalizer F E)
    (hPnotS : ¬ P ≤ TauCeti.GL2NonSplitTorus F E) (hP₁notS : ¬ P₁ ≤ TauCeti.GL2NonSplitTorus F E)
    {k : ℕ} (hk : k = 1 ∨ k = 2) (hPcard : Nat.card P = 2 ^ k)
    (hP₁card : Nat.card P₁ = 2 ^ k) (hiso : Nonempty (P ≃* P₁)) :
    ∃ d ∈ TauCeti.GL2NonSplitTorus F E, MulAut.conj d • P = P₁ := by
  obtain ⟨ePP₁⟩ := hiso
  by_cases hPcyc : IsCyclic P
  · have hP₁cyc : IsCyclic P₁ := isCyclic_of_surjective ePP₁ ePP₁.surjective
    have hs : 2 ^ k = 2 ∨ 2 ^ k = 4 := by
      rcases hk with rfl | rfl <;> [left; right] <;> norm_num
    obtain ⟨u, hu_coset, hu_ord, hP_eq⟩ :=
      exists_generator_notMem_nonSplitTorus_of_isCyclic hPN hPnotS hPcyc hPcard
    obtain ⟨u₁, hu₁_coset, hu₁_ord, hP₁_eq⟩ :=
      exists_generator_notMem_nonSplitTorus_of_isCyclic hP₁N hP₁notS hP₁cyc hP₁card
    obtain ⟨d, hdS, hconj⟩ :=
      elmts_of_ordr_2_and_4_in_N hu_coset hu₁_coset hs hu_ord hu₁_ord
    refine ⟨d, hdS, ?_⟩
    rw [hP_eq, hP₁_eq, mulAut_conj_smul_zpowers, hconj]
  · have hP₁notCyc : ¬ IsCyclic P₁ := fun h ↦
      hPcyc (isCyclic_of_surjective ePP₁.symm ePP₁.symm.surjective)
    have hk2 : k = 2 := by
      rcases hk with rfl | rfl
      · exfalso
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact hPcyc (isCyclic_of_prime_card (by simpa using hPcard))
      · rfl
    subst hk2
    have hP4 : Nat.card P = 4 := by simpa using hPcard
    have hP₁4 : Nat.card P₁ = 4 := by simpa using hP₁card
    obtain ⟨hinf_card, u, hu_coset, hu_ord, hP_eq⟩ :=
      klein_four_sylow_decomp hPN hPnotS hPcyc hP4
    obtain ⟨hinf₁_card, u₁, hu₁_coset, hu₁_ord, hP₁_eq⟩ :=
      klein_four_sylow_decomp hP₁N hP₁notS hP₁notCyc hP₁4
    have hinf_eq : P ⊓ TauCeti.GL2NonSplitTorus F E = P₁ ⊓ TauCeti.GL2NonSplitTorus F E :=
      eq_of_le_nonSplitTorus_of_card_eq inf_le_right inf_le_right (hinf_card.trans hinf₁_card.symm)
    obtain ⟨d, hdS, hconj⟩ :=
      elmts_of_ordr_2_and_4_in_N hu_coset hu₁_coset (Or.inl rfl) hu_ord hu₁_ord
    refine ⟨d, hdS, ?_⟩
    rw [hP_eq, hP₁_eq, mulAut_conj_smul_sup,
      mulAut_conj_smul_eq_self_of_le_nonSplitTorus hdS inf_le_right,
      hinf_eq, mulAut_conj_smul_zpowers, hconj]

/-- **Theorem 3 (`Conjgcy_clases_of_prmtve_sbgrps`)** (repaired statement): every cube-free
primitive $p'$-subgroup $H \le N(2, q)$ of order $m$ satisfies $N_{\mathrm{pr}}(m, H) = 1$, i.e.,
every primitive subgroup $K \le \mathrm{GL}(2, q)$ of order $m$ isomorphic to $H$ is conjugate to
$H$ in $\mathrm{GL}(2, q)$. -/
theorem conjgcy_clases_of_prmtve_sbgrps {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {H : Subgroup (GL (Fin 2) F)}
    (hHN : H ≤ nonSplitTorusNormalizer F E) (hHprim : IsPrimitiveGL2Subgroup H)
    {m : ℕ} (hm : Nat.card H = m) (hcube : Nat.Cubefree m)
    (hcop : (ringChar F).Coprime m) :
    numPrimClasses F m H = 1 := by
  rw [numPrimClasses_def]
  refine numConjClasses_eq_one_of_forall_conj hHprim hm ?_
  intro K hKprim hKm ⟨eKH⟩
  have hHsolv : Group.IsSolvable H := isSolvable_of_le_nonSplitTorusNormalizer hHN
  have hKsolv : Group.IsSolvable K :=
    Group.isSolvable_of_surjective (f := eKH.symm.toMonoidHom) eKH.symm.surjective
  have hKcube : Nat.Cubefree (Nat.card K) := hKm ▸ hcube
  have hKcop : (ringChar F).Coprime (Nat.card K) := hKm ▸ hcop
  obtain ⟨C, hH₁N, -⟩ :=
    (strctre_of_cbe_fre_sbgrps_of_GL (E := E) hKsolv hKcube hKcop).2.2 hKprim
  let H₁ := MulAut.conj C • K
  let φCK : K ≃* H₁ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj C)).subgroupMap K
  have hH₁prim : IsPrimitiveGL2Subgroup H₁ := (isPrimitiveGL2Subgroup_conj_smul_iff C K).mpr hKprim
  have hH₁m : Nat.card H₁ = m := (Nat.card_congr φCK.toEquiv).symm.trans hKm
  let eHH₁ : H ≃* H₁ := eKH.symm.trans φCK
  suffices hsuff : ∃ d ∈ TauCeti.GL2NonSplitTorus F E, MulAut.conj d • H = H₁ by
    obtain ⟨d, -, hd⟩ := hsuff
    refine ⟨C⁻¹ * d, ?_⟩
    rw [map_mul, mul_smul, hd]
    change MulAut.conj C⁻¹ • (MulAut.conj C • K) = K
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  by_cases hHcyc : IsCyclic H
  · have hH₁cyc : IsCyclic H₁ := isCyclic_of_surjective eHH₁ eHH₁.surjective
    have hHS : H ≤ TauCeti.GL2NonSplitTorus F E :=
      (isCyclic_iff_le_nonSplitTorus_of_isPrimitive hHN hHprim).mp hHcyc
    have hH₁S : H₁ ≤ TauCeti.GL2NonSplitTorus F E :=
      (isCyclic_iff_le_nonSplitTorus_of_isPrimitive hH₁N hH₁prim).mp hH₁cyc
    exact ⟨1, (TauCeti.GL2NonSplitTorus F E).one_mem,
      by simp [eq_of_le_nonSplitTorus_of_card_eq hHS hH₁S (hm.trans hH₁m.symm)]⟩
  · have hH₁notCyc : ¬ IsCyclic H₁ := fun h ↦
      hHcyc (isCyclic_of_surjective eHH₁.symm eHH₁.symm.surjective)
    have hHnotS : ¬ H ≤ TauCeti.GL2NonSplitTorus F E := fun hHS ↦
      hHcyc ((isCyclic_iff_le_nonSplitTorus_of_isPrimitive hHN hHprim).mpr hHS)
    have hH₁notS : ¬ H₁ ≤ TauCeti.GL2NonSplitTorus F E := fun hH₁S ↦
      hH₁notCyc ((isCyclic_iff_le_nonSplitTorus_of_isPrimitive hH₁N hH₁prim).mpr hH₁S)
    obtain ⟨L, P, hLS, hLnorm, hPH, _, hPcard, _, hdisj, hsup, hnotPS⟩ :=
      nonSplitNormalizer_sylow_decomp hHN
    obtain ⟨L₁, P₁, hL₁S, hL₁norm, hP₁H₁, _, hP₁card, _, hdisj₁, hsup₁, hnotP₁S⟩ :=
      nonSplitNormalizer_sylow_decomp hH₁N
    have hPnotS : ¬ P ≤ TauCeti.GL2NonSplitTorus F E := hnotPS hHnotS
    have hP₁notS : ¬ P₁ ≤ TauCeti.GL2NonSplitTorus F E := hnotP₁S hH₁notS
    have hLH : L ≤ H := hsup ▸ le_sup_left
    have hL₁H₁ : L₁ ≤ H₁ := by dsimp only [H₁]; rw [← hsup₁]; exact le_sup_left
    have hLP_mul : Nat.card L * Nat.card P = m :=
      hm ▸ natCard_mul_eq_of_normal_disjoint_sup hLH hPH hLnorm hdisj hsup
    have hL₁P₁_mul : Nat.card L₁ * Nat.card P₁ = m :=
      hH₁m ▸ natCard_mul_eq_of_normal_disjoint_sup hL₁H₁ hP₁H₁ hL₁norm hdisj₁ hsup₁
    have hPcard_m : Nat.card P = 2 ^ m.factorization 2 := hm ▸ hPcard
    have hP₁card_m : Nat.card P₁ = 2 ^ m.factorization 2 := hH₁m ▸ hP₁card
    have hLcard_eq : Nat.card L = Nat.card L₁ := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) (m.factorization 2))
      calc Nat.card L * 2 ^ m.factorization 2
          = Nat.card L * Nat.card P := by rw [hPcard_m]
        _ = m := hLP_mul
        _ = Nat.card L₁ * Nat.card P₁ := hL₁P₁_mul.symm
        _ = Nat.card L₁ * 2 ^ m.factorization 2 := by rw [hP₁card_m]
    have hLeq : L = L₁ := eq_of_le_nonSplitTorus_of_card_eq hLS hL₁S hLcard_eq
    have hPN : P ≤ nonSplitTorusNormalizer F E := hPH.trans hHN
    have hP₁N : P₁ ≤ nonSplitTorusNormalizer F E := hP₁H₁.trans hH₁N
    have hk_ge : 1 ≤ m.factorization 2 := by
      by_contra hk0
      have hk_zero : m.factorization 2 = 0 := by omega
      have hP1 : Nat.card P = 1 := by rw [hPcard_m, hk_zero, pow_zero]
      have hPbot : P = ⊥ := Subgroup.card_eq_one.mp hP1
      exact hPnotS (hPbot ▸ bot_le)
    have hk_le : m.factorization 2 ≤ 2 :=
      (Nat.cubefree_iff_factorization_le_two hcube.ne_zero).mp hcube 2
    have hk_cases : m.factorization 2 = 1 ∨ m.factorization 2 = 2 := by omega
    have hisoP : Nonempty (P ≃* P₁) :=
      mulEquiv_sylow_two_of_mulEquiv eHH₁ hPH hP₁H₁ hPcard hP₁card
    obtain ⟨d, hdS, hdP⟩ :=
      conj_sylow_two_in_nonSplitTorus hPN hP₁N hPnotS hP₁notS hk_cases hPcard_m hP₁card_m hisoP
    refine ⟨d, hdS, ?_⟩
    dsimp only [H₁]
    rw [← hsup, ← hsup₁, mulAut_conj_smul_sup,
      mulAut_conj_smul_eq_self_of_le_nonSplitTorus hdS hLS, hLeq, hdP]

end RepairedTheorem3

/-! ### Non-vacuity witnesses for `elmts_of_ordr_2_and_4_in_N` and Theorem 3 -/

section NonVacuity

/-- Over $\mathbb{F}_5$, the non-split coset $S(2, 5) b$ contains elements of order $2$ and of
order $4$. -/
theorem exists_inNonSplitCoset_orderOf_two_and_four_zmod_five :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 5) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 5) E) (g₂ g₄ : GL (Fin 2) (ZMod 5)),
      inNonSplitCoset (F := ZMod 5) (E := E) g₂ ∧ orderOf g₂ = 2 ∧
      inNonSplitCoset (F := ZMod 5) (E := E) g₄ ∧ orderOf g₄ = 4 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 5)
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → ZMod 5) (TauCeti.nonSplitTorusBasis (ZMod 5) E).equivFun.toEquiv.symm
  let g₂ : GL (Fin 2) (ZMod 5) := nonSplitTorusFrob (ZMod 5) E
  have hg₂_coset : inNonSplitCoset (F := ZMod 5) (E := E) g₂ := by
    rw [inNonSplitCoset_iff]
    change nonSplitTorusFrob (ZMod 5) E * nonSplitTorusFrob (ZMod 5) E ∈ _
    rw [nonSplitTorusFrob_mul_self]
    exact (TauCeti.GL2NonSplitTorus (ZMod 5) E).one_mem
  have hg₂_ord : orderOf g₂ = 2 := by
    refine orderOf_eq_prime (show g₂ ^ 2 = 1 by
      change nonSplitTorusFrob (ZMod 5) E ^ 2 = 1
      rw [sq]
      exact nonSplitTorusFrob_mul_self (ZMod 5) E) ?_
    intro h1
    exact nonSplitTorusFrob_notMem_nonSplitTorus
      (h1 ▸ (TauCeti.GL2NonSplitTorus (ZMod 5) E).one_mem)
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective (ZMod 5) E (-1 : (ZMod 5)ˣ)
  have hnorm_x : TauCeti.Algebra.normUnits (ZMod 5) x = -1 := by
    ext
    rw [TauCeti.Algebra.coe_normUnits]
    simpa [Units.ext_iff] using hx
  let g₄ : GL (Fin 2) (ZMod 5) :=
    TauCeti.GL2NonSplitTorusHom (ZMod 5) E x * nonSplitTorusFrob (ZMod 5) E
  have hg₄_coset : inNonSplitCoset (F := ZMod 5) (E := E) g₄ :=
    inNonSplitCoset_iff_exists_hom.mpr ⟨x, rfl⟩
  have hg₄_sq : g₄ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 5)ˣ) := by
    rw [← hnorm_x]
    exact nonSplitCoset_sq x
  have hg₄_pow4 : g₄ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hg₄_sq, ← map_pow]
    simp
  have hg₄_sq_ne : g₄ ^ 2 ≠ 1 := by
    rw [hg₄_sq]
    intro h1
    have hneg : (-1 : (ZMod 5)ˣ) = 1 := scalar_fin_two_injective (h1.trans (map_one _).symm)
    have hval : (-1 : ZMod 5) = 1 := by simpa using congrArg Units.val hneg
    have h2z : ((2 : ℕ) : ZMod 5) = 0 := by linear_combination -hval
    have hdvd52 : 5 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 5).mp h2z
    omega
  have hg₄_ord : orderOf g₄ = 4 := by
    have hdvd4 : orderOf g₄ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hg₄_pow4
    have hndvd2 : ¬ orderOf g₄ ∣ 2 := fun h ↦
      hg₄_sq_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf g₄ := (isOfFinOrder_of_finite g₄).orderOf_pos
    have hle4 : orderOf g₄ ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases h : orderOf g₄ <;> simp_all
  exact ⟨E, inferInstance, inferInstance, inferInstance, g₂, g₄, hg₂_coset, hg₂_ord, hg₄_coset,
    hg₄_ord⟩

/-- Non-cyclic non-vacuity witness for `conjgcy_clases_of_prmtve_sbgrps`: over $\mathbb{F}_5$,
$N(2, 5)$ contains a non-cyclic primitive cube-free $5'$-subgroup $H = L \rtimes \langle b
\rangle \cong S_3$ of order $6$, for which `conjgcy_clases_of_prmtve_sbgrps` yields
$N_{\mathrm{pr}}(6, H) = 1$. -/
theorem exists_nonCyclic_primitive_cubefree_zmod_five :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 5) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 5) E) (H : Subgroup (GL (Fin 2) (ZMod 5))),
      H ≤ nonSplitTorusNormalizer (ZMod 5) E ∧ ¬ IsCyclic H ∧ IsPrimitiveGL2Subgroup H ∧
      Nat.card H = 6 ∧ Nat.Cubefree 6 ∧ (ringChar (ZMod 5)).Coprime 6 ∧
      numPrimClasses (ZMod 5) 6 H = 1 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 5)
  have _ : Finite E :=
    Finite.of_equiv (Fin 2 → ZMod 5) (TauCeti.nonSplitTorusBasis (ZMod 5) E).equivFun.toEquiv.symm
  let S := TauCeti.GL2NonSplitTorus (ZMod 5) E
  have _ : Finite S :=
    Finite.of_equiv Eˣ (TauCeti.GL2NonSplitTorus.unitsEquiv (F := ZMod 5) (E := E)).toEquiv
  have _ : IsCyclic S :=
    (MulEquiv.isCyclic
      (TauCeti.GL2NonSplitTorus.unitsEquiv (F := ZMod 5) (E := E)).symm).mpr inferInstance
  have hcardS : Nat.card S = 24 := by
    rw [TauCeti.GL2NonSplitTorus.natCard_eq, Nat.card_zmod]
    norm_num
  obtain ⟨L₀, hcardL₀, hL₀_uniq⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard
    (G := S) (by rw [hcardS]; norm_num : 3 ∣ Nat.card S)
  let L : Subgroup (GL (Fin 2) (ZMod 5)) := L₀.map S.subtype
  have hLS : L ≤ S := Subgroup.map_subtype_le L₀
  have hcardL : Nat.card L = 3 := by
    rw [← hcardL₀]
    exact (Nat.card_congr (L₀.equivMapOfInjective S.subtype S.subtype_injective).toEquiv).symm
  let b : GL (Fin 2) (ZMod 5) := nonSplitTorusFrob (ZMod 5) E
  let P : Subgroup (GL (Fin 2) (ZMod 5)) := Subgroup.zpowers b
  let H : Subgroup (GL (Fin 2) (ZMod 5)) := L ⊔ P
  have hHN : H ≤ nonSplitTorusNormalizer (ZMod 5) E :=
    sup_le (hLS.trans (nonSplitTorus_le_normalizer (ZMod 5) E))
      (Subgroup.zpowers_le.mpr (nonSplitTorusFrob_mem_normalizer (ZMod 5) E))
  have hb_ord : orderOf b = 2 := by
    refine orderOf_eq_prime (show b ^ 2 = 1 by
      change nonSplitTorusFrob (ZMod 5) E ^ 2 = 1
      rw [sq]
      exact nonSplitTorusFrob_mul_self (ZMod 5) E) ?_
    intro h1
    exact nonSplitTorusFrob_notMem_nonSplitTorus (h1 ▸ S.one_mem)
  have hcardP : Nat.card P = 2 := by rw [Nat.card_zpowers, hb_ord]
  have hdisj : Disjoint L P := by
    rw [disjoint_iff, eq_bot_iff]
    intro g hg
    have hdvd3 : orderOf (⟨g, hg.1⟩ : L) ∣ Nat.card L := orderOf_dvd_natCard _
    rw [hcardL] at hdvd3
    have hdvd2 : orderOf (⟨g, hg.2⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
    rw [hcardP] at hdvd2
    have h3 : orderOf g ∣ 3 := by simpa [Subgroup.orderOf_mk] using hdvd3
    have h2 : orderOf g ∣ 2 := by simpa [Subgroup.orderOf_mk] using hdvd2
    have h1 : orderOf g = 1 := Nat.eq_one_of_dvd_coprimes (by decide) h3 h2
    exact orderOf_eq_one_iff.mp h1
  have hLnorm : (L.subgroupOf H).Normal := by
    have hSN := nonSplitTorus_normal_in_normalizer (ZMod 5) E
    constructor
    intro ⟨l, hlH⟩ hlL ⟨h, hhH⟩
    rw [Subgroup.mem_subgroupOf] at hlL ⊢
    have hconjS : h * l * h⁻¹ ∈ S :=
      Subgroup.mem_subgroupOf.mp (hSN.conj_mem ⟨l, nonSplitTorus_le_normalizer _ _ (hLS hlL)⟩
        (hLS hlL) ⟨h, hHN hhH⟩)
    have hord_l : l ^ 3 = 1 := by
      have hdvd : orderOf (⟨l, hlL⟩ : L) ∣ Nat.card L := orderOf_dvd_natCard _
      rw [hcardL, Subgroup.orderOf_mk] at hdvd
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hconj_pow : (h * l * h⁻¹) ^ 3 = 1 := by
      rw [← MulAut.conj_apply h l, ← map_pow, MulAut.conj_apply, hord_l, mul_one, mul_inv_cancel]
    have hcard_z : Nat.card (Subgroup.zpowers (⟨h * l * h⁻¹, hconjS⟩ : S)) ∣ 3 := by
      rw [Nat.card_zpowers, Subgroup.orderOf_mk]
      exact orderOf_dvd_iff_pow_eq_one.mpr hconj_pow
    have hle_L₀ : Subgroup.zpowers (⟨h * l * h⁻¹, hconjS⟩ : S) ≤ L₀ := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hcard_z with h1 | h3
      · have hbot : Subgroup.zpowers (⟨h * l * h⁻¹, hconjS⟩ : S) = ⊥ := Subgroup.card_eq_one.mp h1
        rw [hbot]
        exact bot_le
      · exact (hL₀_uniq _ h3).le
    exact Subgroup.mem_map.mpr ⟨⟨h * l * h⁻¹, hconjS⟩,
      hle_L₀ (Subgroup.mem_zpowers _), rfl⟩
  have hcardH : Nat.card H = 6 := by
    rw [← natCard_mul_eq_of_normal_disjoint_sup le_sup_left le_sup_right hLnorm hdisj rfl,
      hcardL, hcardP]
  have hirrH : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup H := by
    have _ : IsCyclic L :=
      (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hLS).symm).mpr inferInstance
    obtain ⟨⟨g, hgL⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L)
    have hg_ord3 : orderOf g = 3 := by simpa [Subgroup.orderOf_mk, hcardL] using hg_ord
    obtain ⟨x, hx⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp (hLS hgL)
    have hx_nf : (x : E) ∉ Set.range (algebraMap (ZMod 5) E) := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact x.ne_zero (by rw [← hc, map_zero])
      let cu := Units.mk0 c hc0
      have hxu : x = Units.map (algebraMap (ZMod 5) E : ZMod 5 →* E) cu := Units.ext hc.symm
      have hcu4 : cu ^ 4 = 1 := by
        have hcu_card : Nat.card (ZMod 5)ˣ = 4 := by rw [Nat.card_units, Nat.card_zmod]
        rw [← hcu_card]
        exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard cu)
      have hx4 : x ^ 4 = 1 := by rw [hxu, ← map_pow, hcu4, map_one]
      have hg4 : g ^ 4 = 1 := by rw [← hx, ← map_pow, hx4, map_one]
      have hdvd : 3 ∣ 4 := hg_ord3 ▸ orderOf_dvd_iff_pow_eq_one.mpr hg4
      omega
    intro hred
    obtain ⟨C, hC⟩ :=
      (Matrix.GeneralLinearGroup.isReducibleGL2Subgroup_iff_exists_conj_upperTriangular H).mp hred
    have hmemB :
        C⁻¹ * TauCeti.GL2NonSplitTorusHom (ZMod 5) E x * C ∈ TauCeti.GL2Borel (ZMod 5) := by
      rw [TauCeti.GL2Borel.mem_iff, ← Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff,
        hx]
      exact hC g (Subgroup.mem_sup_left hgL)
    exact absurd (by simpa using hmemB) (TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel hx_nf C⁻¹)
  have hnot_imp : ¬ IsImprimitiveGL2Subgroup H := by
    intro himp
    obtain ⟨C, hCM⟩ := exists_conj_le_monomialSubgroup_of_isImprimitive himp
    have hcard_eq : Nat.card ↥(MulAut.conj C • H) = 6 := by
      rw [← hcardH]
      exact (Nat.card_congr ((MulDistribMulAction.toMulEquiv (GL (Fin 2) (ZMod 5))
        (MulAut.conj C)).subgroupMap H).toEquiv).symm
    have hdvd : 6 ∣ Nat.card (monomialSubgroup (ZMod 5)) :=
      hcard_eq ▸ Subgroup.card_dvd_of_le hCM
    rw [natCard_monomialSubgroup, Nat.card_zmod] at hdvd
    omega
  have hprimH : IsPrimitiveGL2Subgroup H := isPrimitiveGL2Subgroup_iff.mpr ⟨hirrH, hnot_imp⟩
  have hnot_cyc : ¬ IsCyclic H := by
    intro hcyc
    have hHS : H ≤ S := (isCyclic_iff_le_nonSplitTorus_of_isPrimitive hHN hprimH).mp hcyc
    exact nonSplitTorusFrob_notMem_nonSplitTorus
      (hHS (Subgroup.mem_sup_right (Subgroup.mem_zpowers b)))
  have hcube6 : Nat.Cubefree 6 := by
    rw [Nat.cubefree_iff]
    intro p hp hp3
    have hle := Nat.le_of_dvd (by decide) hp3
    have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hcop6 : (ringChar (ZMod 5)).Coprime 6 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  exact ⟨E, inferInstance, inferInstance, inferInstance, H, hHN, hnot_cyc, hprimH, hcardH,
    hcube6, hcop6, conjgcy_clases_of_prmtve_sbgrps hHN hprimH hcardH hcube6 hcop6⟩

end NonVacuity

end Papers.arxiv_2409_08571
