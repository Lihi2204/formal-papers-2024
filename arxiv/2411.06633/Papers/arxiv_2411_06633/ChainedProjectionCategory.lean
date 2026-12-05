module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06633.ChainCategory

/-!
# Chained Projection Categories

Formalization of Section 5 of `DRC.tex`: weak projection categories
`WeakProjCat`, projection categories `ProjCat` and `PCCat`, weak chained projection categories
`WeakChainedProjCat` and `WCPCCat` with evaluation maps `EvalMap`, and chained projection
categories `ChainedProjCat` and `CPCCat`, together with the functors from `DRCCat` at each stage
(`pcFunctor`, `wcpcFunctor`, `bCFunctor`) and a non-Ehresmann witness on `RectBandTwo`.

## Main declarations

- **Weak projection categories**: `WeakProjCat`, `WeakProjCat.ext`,
  `WeakProjCat.ofBiorderedCatExt`, `thMap`, `deMap`,
  `th_vtMap_eq`, `de_vdMap_eq`, `th_ranObj_comp_thMap`,
  `de_domObj_comp_deMap`, `thMap_leftRestrict`,
  `deMap_rightRestrict`, `vtMap_val_eq_thMap`, `vdMap_val_eq_deMap`,
  `drcWeakProjCat`, `drcWeakProjCat_vtMap_val`,
  `drcWeakProjCat_thMap_val`, `drcWeakProjCat_vdMap_val`,
  `drcWeakProjCat_deMap_val`.
- **Projection categories**: `ProjCat`, `ProjCat.ext`,
  `ProjCat.thMap_rightRestrict_apply`, `ProjCat.deMap_leftRestrict_apply`,
  `PCHom`, `PCHom.vPAHom`, `PCEquiv`, `PCCat`,
  `drcProjCat`, `bPCHom`, `pcFunctor`.
- **Weak chained projection categories**: `EvalMap`, `EvalMap.eval_dom`,
  `EvalMap.eval_ran`, `EvalMap.eval_chainMk_domObj`,
  `EvalMap.eval_chainMk_ranObj`, `EvalMap.evalPair`,
  `eval_chainPair_self`, `dom_eval_chainPair`, `ran_eval_chainPair`,
  `domObj_eval_chainPair`, `ranObj_eval_chainPair`,
  `leftRestrict_evalPair`, `rightRestrict_evalPair`,
  `WeakChainedProjCat`, `WeakChainedProjCat.ext`, `WCPCHom`,
  `WCPCEquiv`, `WCPCCat`, `drcEval`, `drcEval_chainMk`,
  `drcEval_chainPair`, `drcWeakChainedProjCat`, `bWCPCHom`,
  `wcpcFunctor`.
- **Chained projection categories**: `projE`, `projE1`, `projE2`,
  `projF1`, `projF2`, `projFFinal`, `projE_le`,
  `projE1_le`, `projE2_le`, `projF_projE_projE1`,
  `projF_projE_projE2`, `projE1_eq_domObj_rightRestrict_leftRestrict`,
  `projFFinal_le`, `projF1_le`, `projF2_le`,
  `projF_projF1_projFFinal`, `projF_projF2_projFFinal`,
  `projF2_eq_ranObj_leftRestrict_rightRestrict`, `lamMor`, `rhoMor`,
  `ChainedProjCat`, `ChainedProjCat.ext`,
  `ChainedProjCat.ext_of_biorderedCat`, `CPCHom`, `CPCEquiv`,
  `CPCCat`, `cpcToWCPCFunctor`, `drc_lamMor_eq`,
  `drc_rhoMor_eq`, `drcChainedProjCat`, `bCHom`,
  `bCFunctor`, `RectBandTwo.exists_nontrivial_cpc_rectBandTwo`.

## Source correspondence

- `DRC.tex`, Section 5 (`\label{sect:CPC}`, lines 1463–1875):
  - Subsection 5.1 (`\label{subsect:WPC}`, lines 1471–1547): `WeakProjCat`, `\eqref{eq:ThDe}`
    (`thMap`, `deMap`), `\label{lem:Thpa}` (`\label{Thpa1}`–`\label{Thpa4}`),
    `\label{lem:PSCS}` (`drcWeakProjCat`), `\eqref{eq:Rpa}`.
  - Subsection 5.2 (`\label{subsect:PC}`, lines 1552–1592): `\label{defn:PC}` and `\label{C1}`
    (`ProjCat`, `PCHom`, `PCEquiv`, `PCCat`), `\label{prop:PSCS}` (`drcProjCat`, `pcFunctor`).
  - Subsection 5.3 (`\label{subsect:WCPC}`, lines 1595–1691): `EvalMap`, `\label{lem:vepq}`
    (`\label{vepq1}`–`\label{vepq3}`), `\label{defn:WCPC}` (`WeakChainedProjCat`, `WCPCHom`,
    `WCPCEquiv`, `WCPCCat`), `\label{lem:veS}` and `\eqref{eq:Dp1k}` (`drcEval`),
    `\label{prop:PSCSveS}` (`drcWeakChainedProjCat`, `wcpcFunctor`).
  - Subsection 5.4 (`\label{subsect:CPC}`, lines 1701–1875): `\label{defn:ef}` and `\eqref{eq:ef}`
    (`projE`–`projFFinal`), `\label{lem:ef}` (`\label{ef1}`–`\label{ef6}`), `\label{defn:lamrho}`
    and `\eqref{eq:lamrho}` (`lamMor`, `rhoMor`), `\label{defn:CPC}` and `\label{C2}`
    (`ChainedProjCat`, `CPCHom`, `CPCCat`, `cpcToWCPCFunctor`), `\label{thm:Cfunctor}` and
    `\eqref{eq:ebf}` (`drc_lamMor_eq`, `drc_rhoMor_eq`, `drcChainedProjCat`, `bCHom`, `bCFunctor`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633
open CategoryTheory
open ProjectionAlgebra (th de)
universe u v w

/-! ### 1. Weak projection categories -/

/-- A weak projection category: a biordered category `C` together with a projection algebra
structure on `SmallAlgCat.Obj C` whose natural order `paLE` agrees with the object order `≤`. -/
class WeakProjCat (C : Type u) extends BiorderedCat C where
  /-- Projection algebra structure on the objects of `C`. -/
  [toProjAlg : ProjectionAlgebra (SmallAlgCat.Obj C)]
  /-- Compatibility of the biordered object order and `paLE`. -/
  obj_le_iff_paLE : ∀ p q : SmallAlgCat.Obj C, p ≤ q ↔ paLE p q
attribute [instance_reducible, instance] WeakProjCat.toProjAlg

namespace WeakProjCat
/-- Extensionality for `WeakProjCat` structures on the same carrier `C`. -/
@[ext] theorem ext {C : Type u} {w₁ w₂ : WeakProjCat C}
    (hbc : w₁.toBiorderedCat = w₂.toBiorderedCat)
    (hpa : HEq w₁.toProjAlg w₂.toProjAlg) : w₁ = w₂ := by
  cases w₁; cases w₂; dsimp only at hbc hpa; subst hbc; cases hpa; rfl
/-- Extensionality for `WeakProjCat` structures sharing a given `BiorderedCat` instance. -/
theorem ofBiorderedCatExt {C : Type u} [bc : BiorderedCat C] {w₁ w₂ : WeakProjCat C}
    (hpa : HEq w₁.toProjAlg w₂.toProjAlg)
    (h₁ : w₁.toBiorderedCat = bc := by rfl)
    (h₂ : w₂.toBiorderedCat = bc := by rfl) : w₁ = w₂ :=
  ext (h₁.trans h₂.symm) hpa
end WeakProjCat

section WeakProjMaps
variable {C : Type u} [WeakProjCat C]
/-- Extended right-action map $\Theta_a = \theta_{\mathbf{d}(a)} \vartheta_a$
(`\eqref{eq:ThDe}`). -/
noncomputable def thMap (a : C) (p : SmallAlgCat.Obj C) : SmallAlgCat.Obj C :=
  (vtMap a ⟨th (SmallAlgCat.domObj a) p,
    Set.mem_Iic.mpr ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _))⟩).1
/-- Extended left-action map $\Delta_a = \delta_{\mathbf{r}(a)} \delta_a$ (`\eqref{eq:ThDe}`). -/
noncomputable def deMap (a : C) (q : SmallAlgCat.Obj C) : SmallAlgCat.Obj C :=
  (vdMap a ⟨de (SmallAlgCat.ranObj a) q,
    Set.mem_Iic.mpr ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _))⟩).1
lemma thMap_def (a : C) (p : SmallAlgCat.Obj C) : thMap a p = (vtMap a ⟨th (SmallAlgCat.domObj a) p,
    Set.mem_Iic.mpr ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _))⟩).1 := rfl
lemma deMap_def (a : C) (q : SmallAlgCat.Obj C) : deMap a q = (vdMap a ⟨de (SmallAlgCat.ranObj a) q,
    Set.mem_Iic.mpr ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _))⟩).1 := rfl
lemma thMap_le_ranObj (a : C) (p : SmallAlgCat.Obj C) : thMap a p ≤ SmallAlgCat.ranObj a :=
  (vtMap a _).2
lemma deMap_le_domObj (a : C) (q : SmallAlgCat.Obj C) : deMap a q ≤ SmallAlgCat.domObj a :=
  (vdMap a _).2
/-- Restriction of `thMap a` to `p ≤ domObj a` agrees with `vtMap a` (`lem:Thpa (iv)`). -/
lemma thMap_eq_vtMap (a : C) {p : SmallAlgCat.Obj C} (hp : p ≤ SmallAlgCat.domObj a) :
    thMap a p = (vtMap a ⟨p, hp⟩).1 := by
  have heq : th (SmallAlgCat.domObj a) p = p :=
    (paLE_eq_th ((WeakProjCat.obj_le_iff_paLE _ _).mp hp)).symm
  rw [thMap_def]; exact congrArg (fun z ↦ (vtMap a z).1) (Subtype.ext heq)
/-- Restriction of `deMap a` to `q ≤ ranObj a` agrees with `vdMap a` (`lem:Thpa (iv)`). -/
lemma deMap_eq_vdMap (a : C) {q : SmallAlgCat.Obj C} (hq : q ≤ SmallAlgCat.ranObj a) :
    deMap a q = (vdMap a ⟨q, hq⟩).1 := by
  have hde : de (SmallAlgCat.ranObj a) q = q :=
    (paLE_eq_de ((WeakProjCat.obj_le_iff_paLE _ _).mp hq)).symm
  rw [deMap_def]; exact congrArg (fun z ↦ (vdMap a z).1) (Subtype.ext hde)
/-- First half of `lem:Thpa (i)`: $\vartheta_a \theta_{\mathbf{r}(a)} = \vartheta_a$. -/
theorem th_vtMap_eq (a : C) (p : Set.Iic (SmallAlgCat.domObj a)) :
    th (SmallAlgCat.ranObj a) (vtMap a p).1 = (vtMap a p).1 :=
  (paLE_eq_th ((WeakProjCat.obj_le_iff_paLE _ _).mp (vtMap a p).2)).symm
/-- Second half of `lem:Thpa (i)`: $\delta_a \delta_{\mathbf{d}(a)} = \delta_a$. -/
theorem de_vdMap_eq (a : C) (q : Set.Iic (SmallAlgCat.ranObj a)) :
    de (SmallAlgCat.domObj a) (vdMap a q).1 = (vdMap a q).1 :=
  (paLE_eq_de ((WeakProjCat.obj_le_iff_paLE _ _).mp (vdMap a q).2)).symm
@[simp, grind =] lemma th_ranObj_thMap (a : C) (p : SmallAlgCat.Obj C) :
    th (SmallAlgCat.ranObj a) (thMap a p) = thMap a p :=
  (paLE_eq_th ((WeakProjCat.obj_le_iff_paLE _ _).mp (thMap_le_ranObj a p))).symm
@[simp, grind =] lemma de_domObj_deMap (a : C) (q : SmallAlgCat.Obj C) :
    de (SmallAlgCat.domObj a) (deMap a q) = deMap a q :=
  (paLE_eq_de ((WeakProjCat.obj_le_iff_paLE _ _).mp (deMap_le_domObj a q))).symm
/-- Composition form of `lem:Thpa (ii)`: $\Theta_a \theta_{\mathbf{r}(a)} = \Theta_a$. -/
theorem th_ranObj_comp_thMap (a : C) : th (SmallAlgCat.ranObj a) ∘ thMap a = thMap a :=
  funext (th_ranObj_thMap a)
/-- Composition form of `lem:Thpa (ii)`: $\Delta_a \delta_{\mathbf{d}(a)} = \Delta_a$. -/
theorem de_domObj_comp_deMap (a : C) : de (SmallAlgCat.domObj a) ∘ deMap a = deMap a :=
  funext (de_domObj_deMap a)
@[simp, grind =] lemma thMap_leftRestrict_apply (p : SmallAlgCat.Obj C) (a : C)
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) (t : SmallAlgCat.Obj C) :
    thMap (leftRestrict p a hpa) t = thMap a (th p t) := by
  have hp_le : p ≤ SmallAlgCat.domObj a := obj_le_iff_leql.mpr hpa
  have hdom : SmallAlgCat.domObj (leftRestrict p a hpa) = p := leftRestrict_domObj hpa
  have hle : th p t ≤ p := (WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE p t)
  have hth := paLE_imp_th_th_left ((WeakProjCat.obj_le_iff_paLE _ _).mp hp_le) t
  rw [thMap_def]
  calc (vtMap (leftRestrict p a hpa) _).1
      = (vtMap (leftRestrict p a hpa) ⟨th p t, Set.mem_Iic.mpr (hle.trans_eq hdom.symm)⟩).1 :=
        congrArg (fun z ↦ (vtMap _ z).1) (Subtype.ext (by dsimp only; rw [hdom]))
    _ = (vtMap a ⟨th p t, hle.trans hp_le⟩).1 := vtMap_leftRestrict a hp_le hle
    _ = thMap a (th p t) := by
        rw [thMap_def]; exact congrArg (fun z ↦ (vtMap a z).1) (Subtype.ext hth.symm)
/-- Function-level left-restriction compatibility (`lem:Thpa (iii)`):
$\Theta_{{}_p\downharpoonleft a} = \theta_p \Theta_a$. -/
theorem thMap_leftRestrict (p : SmallAlgCat.Obj C) (a : C)
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    thMap (leftRestrict p a hpa) = thMap a ∘ th p := funext (thMap_leftRestrict_apply p a hpa)
@[simp, grind =] lemma deMap_rightRestrict_apply (a : C) (q : SmallAlgCat.Obj C)
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) (t : SmallAlgCat.Obj C) :
    deMap (rightRestrict a q hqa) t = deMap a (de q t) := by
  have hq_le : q ≤ SmallAlgCat.ranObj a := obj_le_iff_leqr.mpr hqa
  have hran : SmallAlgCat.ranObj (rightRestrict a q hqa) = q := rightRestrict_ranObj hqa
  have hle : de q t ≤ q := (WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE q t)
  have hde := paLE_imp_de_de_left ((WeakProjCat.obj_le_iff_paLE _ _).mp hq_le) t
  rw [deMap_def]
  calc (vdMap (rightRestrict a q hqa) _).1
      = (vdMap (rightRestrict a q hqa) ⟨de q t, Set.mem_Iic.mpr (hle.trans_eq hran.symm)⟩).1 :=
        congrArg (fun z ↦ (vdMap _ z).1) (Subtype.ext (by dsimp only; rw [hran]))
    _ = (vdMap a ⟨de q t, hle.trans hq_le⟩).1 := vdMap_rightRestrict a hq_le hle
    _ = deMap a (de q t) := by
        rw [deMap_def]; exact congrArg (fun z ↦ (vdMap a z).1) (Subtype.ext hde.symm)
/-- Function-level right-restriction compatibility (`lem:Thpa (iii)`):
$\Delta_{a\downharpoonright_q} = \delta_q \Delta_a$. -/
theorem deMap_rightRestrict (a : C) (q : SmallAlgCat.Obj C)
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) :
    deMap (rightRestrict a q hqa) = deMap a ∘ de q := funext (deMap_rightRestrict_apply a q hqa)
/-- `vtMap a` equals the restriction of `thMap a` (`lem:Thpa (iv)`). -/
theorem vtMap_val_eq_thMap (a : C) (p : Set.Iic (SmallAlgCat.domObj a)) :
    (vtMap a p).1 = thMap a p.1 := (thMap_eq_vtMap a p.2).symm
/-- `vdMap a` equals the restriction of `deMap a` (`lem:Thpa (iv)`). -/
theorem vdMap_val_eq_deMap (a : C) (q : Set.Iic (SmallAlgCat.ranObj a)) :
    (vdMap a q).1 = deMap a q.1 := (deMap_eq_vdMap a q.2).symm
end WeakProjMaps

section DRCWeakProjCat
/-- The weak projection category $(\mathbf{P}(S), \mathcal{C}(S))$ of a DRC-semigroup `S`
(`lem:PSCS`). Marked `@[instance_reducible]` so `toBiorderedCat` and `toProjAlg` stay defeq to
`catOfDRC S` and `drcProjAlg S` at reducible transparency. -/
@[instance_reducible]
def drcWeakProjCat (S : Type u) [DRCSemigroup S] : WeakProjCat S where
  toBiorderedCat := catOfDRC S
  toProjAlg := drcProjAlg S
  obj_le_iff_paLE p q := catOfDRC_obj_le_iff.trans (drcProjAlg_paLE_iff p q).symm
variable {S : Type u} [DRCSemigroup S]
/-- Formula for `vtMap` on `catOfDRC S` (`\eqref{eq:Rpa}`): $(p\vartheta_a) = R(pa)$. -/
theorem drcWeakProjCat_vtMap_val (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a)) :
    (@vtMap S (catOfDRC S) a p).1.1 = DRCSemigroup.r (p.1.1 * a) := by
  let _ := catOfDRC S; rw [vtMap_val, SmallAlgCat.ranObj_val, catOfDRC_ran]
  exact congrArg DRCSemigroup.r (@catOfDRC_leftRestrict S _ p.1 a _)
/-- Formula for `thMap` on `drcWeakProjCat S` (`\eqref{eq:Rpa}`): $(p\Theta_a) = R(pa)$. -/
@[simp, grind =] theorem drcWeakProjCat_thMap_val (a : S) (p : Proj S) :
    (@thMap S (drcWeakProjCat S) a p).1 = DRCSemigroup.r (p.1 * a) := by
  let _ := drcWeakProjCat S; rw [thMap_def, vtMap_val, SmallAlgCat.ranObj_val, catOfDRC_ran]
  have hlr := @catOfDRC_leftRestrict S _ (drcTheta (SmallAlgCat.domObj a) p) a
    (obj_le_iff_leql.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _)))
  calc DRCSemigroup.r (@leftRestrict S (catOfDRC S).toLeftOrderedCat
        ⟨(drcTheta (SmallAlgCat.domObj a) p).1, _⟩ a _)
      = DRCSemigroup.r ((drcTheta (SmallAlgCat.domObj a) p).1 * a) := congrArg DRCSemigroup.r hlr
    _ = DRCSemigroup.r (p.1 * a) := by
        rw [drcTheta_val, ← DRCSemigroup.r_mul_eq, mul_assoc, SmallAlgCat.domObj_val,
          catOfDRC_dom, DRCSemigroup.d_mul]
/-- Formula for `vdMap` on `catOfDRC S` (`\eqref{eq:Rpa}`): $(q\delta_a) = D(aq)$. -/
theorem drcWeakProjCat_vdMap_val (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a)) :
    (@vdMap S (catOfDRC S) a q).1.1 = DRCSemigroup.d (a * q.1.1) := by
  let _ := catOfDRC S; rw [vdMap_val, SmallAlgCat.domObj_val, catOfDRC_dom]
  exact congrArg DRCSemigroup.d (@catOfDRC_rightRestrict S _ a q.1 _)
/-- Formula for `deMap` on `drcWeakProjCat S` (`\eqref{eq:Rpa}`): $(q\Delta_a) = D(aq)$. -/
@[simp, grind =] theorem drcWeakProjCat_deMap_val (a : S) (q : Proj S) :
    (@deMap S (drcWeakProjCat S) a q).1 = DRCSemigroup.d (a * q.1) := by
  let _ := drcWeakProjCat S; rw [deMap_def, vdMap_val, SmallAlgCat.domObj_val, catOfDRC_dom]
  have hrr := @catOfDRC_rightRestrict S _ a (drcDelta (SmallAlgCat.ranObj a) q)
    (obj_le_iff_leqr.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _)))
  calc DRCSemigroup.d (@rightRestrict S (catOfDRC S).toRightOrderedCat
        a ⟨(drcDelta (SmallAlgCat.ranObj a) q).1, _⟩ _)
      = DRCSemigroup.d (a * (drcDelta (SmallAlgCat.ranObj a) q).1) := congrArg DRCSemigroup.d hrr
    _ = DRCSemigroup.d (a * q.1) := by
        rw [drcDelta_val, ← DRCSemigroup.d_mul_eq, ← mul_assoc, SmallAlgCat.ranObj_val,
          catOfDRC_ran, DRCSemigroup.mul_r]
end DRCWeakProjCat

/-! ### 2. Projection categories -/

/-- A projection category: a weak projection category satisfying axiom `(C1)` (`defn:PC`). -/
class ProjCat (C : Type u) extends WeakProjCat C where
  /-- `(C1)` for `thMap`: $\Theta_{a\downharpoonright_q} = \Theta_a \theta_q$. -/
  thMap_rightRestrict : ∀ {a : C} (q : SmallAlgCat.Obj C)
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)),
    thMap (rightRestrict a q hqa) = th q ∘ thMap a
  /-- `(C1)` for `deMap`: $\Delta_{{}_p\downharpoonleft a} = \Delta_a \delta_p$. -/
  deMap_leftRestrict : ∀ (p : SmallAlgCat.Obj C) {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)),
    deMap (leftRestrict p a hpa) = de p ∘ deMap a

namespace ProjCat
/-- Extensionality for `ProjCat` structures on the same carrier `C`. -/
@[ext] theorem ext {C : Type u} {p₁ p₂ : ProjCat C}
    (hbc : p₁.toBiorderedCat = p₂.toBiorderedCat)
    (hpa : HEq p₁.toProjAlg p₂.toProjAlg) : p₁ = p₂ := by
  cases p₁; cases p₂; cases WeakProjCat.ext hbc hpa; rfl
section ApplyLemmas
variable {C : Type u} [ProjCat C]
@[simp, grind =] lemma thMap_rightRestrict_apply {a : C} (q : SmallAlgCat.Obj C)
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) (t : SmallAlgCat.Obj C) :
    thMap (rightRestrict a q hqa) t = th q (thMap a t) :=
  congrFun (ProjCat.thMap_rightRestrict q hqa) t
@[simp, grind =] lemma deMap_leftRestrict_apply (p : SmallAlgCat.Obj C) {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) (t : SmallAlgCat.Obj C) :
    deMap (leftRestrict p a hpa) t = de p (deMap a t) :=
  congrFun (ProjCat.deMap_leftRestrict p hpa) t
end ApplyLemmas
end ProjCat

/-- A morphism of projection categories (`defn:PC`). -/
structure PCHom (C : Type u) (D : Type v) [ProjCat C] [ProjCat D]
    extends BiorderedHom C D where
  /-- Preservation of `th` on objects. -/
  map_th_obj : ∀ p q : SmallAlgCat.Obj C,
    toFunctor.vMap (th p q) = th (toFunctor.vMap p) (toFunctor.vMap q)
  /-- Preservation of `de` on objects. -/
  map_de_obj : ∀ p q : SmallAlgCat.Obj C,
    toFunctor.vMap (de p q) = de (toFunctor.vMap p) (toFunctor.vMap q)

namespace PCHom
/-- Identity morphism on a projection category `C`. -/
def id (C : Type u) [ProjCat C] : PCHom C C where
  toBiorderedHom := BiorderedHom.id C; map_th_obj _ _ := rfl; map_de_obj _ _ := rfl
section HomAPI
variable {C : Type u} {D : Type v} {E : Type w} [ProjCat C] [ProjCat D] [ProjCat E]
/-- `FunLike` instance for `PCHom`. -/
instance instFunLike : FunLike (PCHom C D) C D where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact BiorderedHom.ext (congrFun h)
@[ext] lemma ext {f g : PCHom C D} (h : ∀ a : C, f a = g a) : f = g := DFunLike.ext f g h
@[simp] lemma toBiorderedHom_apply (f : PCHom C D) (a : C) : f.toBiorderedHom a = f a := rfl
@[simp, grind =] lemma map_dom' (f : PCHom C D) (a : C) :
    f (SmallAlgCat.dom a) = SmallAlgCat.dom (f a) := f.toBiorderedHom.map_dom' a
@[simp, grind =] lemma map_ran' (f : PCHom C D) (a : C) :
    f (SmallAlgCat.ran a) = SmallAlgCat.ran (f a) := f.toBiorderedHom.map_ran' a
@[simp, grind =] lemma map_comp' (f : PCHom C D) {a b : C}
    (h : SmallAlgCat.ran a = SmallAlgCat.dom b) :
    f (SmallAlgCat.comp a b h) = SmallAlgCat.comp (f a) (f b)
      ((f.map_ran' a).symm.trans ((congrArg f h).trans (f.map_dom' b))) :=
  f.toBiorderedHom.map_comp' h
lemma map_leql' (f : PCHom C D) {a b : C} (h : LeftOrderedCat.leql a b) :
    LeftOrderedCat.leql (f a) (f b) := f.toBiorderedHom.map_leql' h
lemma map_leqr' (f : PCHom C D) {a b : C} (h : RightOrderedCat.leqr a b) :
    RightOrderedCat.leqr (f a) (f b) := f.toBiorderedHom.map_leqr' h
@[simp, grind =] lemma map_th_obj' (f : PCHom C D) (p q : SmallAlgCat.Obj C) :
    f.toFunctor.vMap (th p q) = th (f.toFunctor.vMap p) (f.toFunctor.vMap q) := f.map_th_obj p q
@[simp, grind =] lemma map_de_obj' (f : PCHom C D) (p q : SmallAlgCat.Obj C) :
    f.toFunctor.vMap (de p q) = de (f.toFunctor.vMap p) (f.toFunctor.vMap q) := f.map_de_obj p q

/-- The induced projection-algebra morphism `vMap` on objects. -/
def vPAHom (f : PCHom C D) : PAHom (SmallAlgCat.Obj C) (SmallAlgCat.Obj D) where
  toFun := f.toFunctor.vMap; map_th := f.map_th_obj; map_de := f.map_de_obj
@[simp, grind =] lemma vPAHom_apply (f : PCHom C D) (p : SmallAlgCat.Obj C) :
    f.vPAHom p = f.toFunctor.vMap p := rfl

/-- A projection-category morphism preserves `thMap`. -/
theorem map_thMap (f : PCHom C D) (a : C) (p : SmallAlgCat.Obj C) :
    f.toFunctor.vMap (thMap a p) = thMap (f a) (f.toFunctor.vMap p) := by
  have h1 : f.toFunctor.vMap (th (SmallAlgCat.domObj a) p) =
      th (SmallAlgCat.domObj (f a)) (f.toFunctor.vMap p) := by
    rw [f.map_th_obj', f.toFunctor.vMap_domObj]; rfl
  have hpa := obj_le_iff_leql.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr
    (th_paLE (SmallAlgCat.domObj a) p))
  have hfa := obj_le_iff_leql.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr
    (th_paLE (SmallAlgCat.domObj (f a)) (f.toFunctor.vMap p)))
  apply SmallAlgCat.Obj.ext
  rw [SmallAlgCat.Functor.vMap_val, thMap_def, vtMap_val, SmallAlgCat.ranObj_val,
    thMap_def, vtMap_val, SmallAlgCat.ranObj_val, f.toBiorderedHom.toFunctor_apply]
  dsimp only
  rw [f.toBiorderedHom.map_ran', f.toBiorderedHom.map_leftRestrict hpa
    (by rw [SmallAlgCat.Functor.vMap_val, ← f.toBiorderedHom.map_dom']; exact f.map_leql' hpa)]
  exact congrArg SmallAlgCat.ran (leftRestrict_unique hfa (leftRestrict_leql _)
    (by rw [leftRestrict_dom]; exact congrArg Subtype.val h1))

/-- A projection-category morphism preserves `deMap`. -/
theorem map_deMap (f : PCHom C D) (a : C) (q : SmallAlgCat.Obj C) :
    f.toFunctor.vMap (deMap a q) = deMap (f a) (f.toFunctor.vMap q) := by
  have h1 : f.toFunctor.vMap (de (SmallAlgCat.ranObj a) q) =
      de (SmallAlgCat.ranObj (f a)) (f.toFunctor.vMap q) := by
    rw [f.map_de_obj', f.toFunctor.vMap_ranObj]; rfl
  have hqa := obj_le_iff_leqr.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr
    (de_paLE (SmallAlgCat.ranObj a) q))
  have hfa := obj_le_iff_leqr.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr
    (de_paLE (SmallAlgCat.ranObj (f a)) (f.toFunctor.vMap q)))
  apply SmallAlgCat.Obj.ext
  rw [SmallAlgCat.Functor.vMap_val, deMap_def, vdMap_val, SmallAlgCat.domObj_val,
    deMap_def, vdMap_val, SmallAlgCat.domObj_val, f.toBiorderedHom.toFunctor_apply]
  dsimp only
  rw [f.toBiorderedHom.map_dom', f.toBiorderedHom.map_rightRestrict hqa
    (by rw [SmallAlgCat.Functor.vMap_val, ← f.toBiorderedHom.map_ran']; exact f.map_leqr' hqa)]
  exact congrArg SmallAlgCat.dom (rightRestrict_unique hfa (rightRestrict_leqr _)
    (by rw [rightRestrict_ran]; exact congrArg Subtype.val h1))

/-- Composition of projection-category morphisms `g ∘ f`. -/
def comp (g : PCHom D E) (f : PCHom C D) : PCHom C E where
  toBiorderedHom := g.toBiorderedHom.comp f.toBiorderedHom
  map_th_obj p q := by
    change g.toFunctor.vMap (f.toFunctor.vMap (th p q)) =
      th (g.toFunctor.vMap (f.toFunctor.vMap p)) (g.toFunctor.vMap (f.toFunctor.vMap q))
    rw [f.map_th_obj', g.map_th_obj']
  map_de_obj p q := by
    change g.toFunctor.vMap (f.toFunctor.vMap (de p q)) =
      de (g.toFunctor.vMap (f.toFunctor.vMap p)) (g.toFunctor.vMap (f.toFunctor.vMap q))
    rw [f.map_de_obj', g.map_de_obj']

@[simp, grind =] lemma id_apply (a : C) : id C a = a := rfl
@[simp, grind =] lemma comp_apply (g : PCHom D E) (f : PCHom C D) (a : C) : comp g f a = g (f a) :=
  rfl
@[simp] lemma id_comp (f : PCHom C D) : comp (id D) f = f := rfl
@[simp] lemma comp_id (f : PCHom C D) : comp f (id C) = f := rfl
@[simp] lemma comp_assoc {F : Type*} [ProjCat F] (h : PCHom E F) (g : PCHom D E)
    (f : PCHom C D) : comp h (comp g f) = comp (comp h g) f := rfl
@[simp] lemma vPAHom_id : (id C).vPAHom = PAHom.id (SmallAlgCat.Obj C) := rfl
@[simp] lemma vPAHom_comp (g : PCHom D E) (f : PCHom C D) :
    (comp g f).vPAHom = g.vPAHom.comp f.vPAHom := rfl
end HomAPI
end PCHom

/-- An isomorphism of projection categories. -/
structure PCEquiv (C : Type u) (D : Type v) [ProjCat C] [ProjCat D]
    extends BiorderedEquiv C D where
  /-- Preservation of `th` on objects. -/
  map_th_obj' : ∀ p q : SmallAlgCat.Obj C,
    toBiorderedEquiv.toBiorderedHom.toFunctor.vMap (th p q) =
      th (toBiorderedEquiv.toBiorderedHom.toFunctor.vMap p)
        (toBiorderedEquiv.toBiorderedHom.toFunctor.vMap q)
  /-- Preservation of `de` on objects. -/
  map_de_obj' : ∀ p q : SmallAlgCat.Obj C,
    toBiorderedEquiv.toBiorderedHom.toFunctor.vMap (de p q) =
      de (toBiorderedEquiv.toBiorderedHom.toFunctor.vMap p)
        (toBiorderedEquiv.toBiorderedHom.toFunctor.vMap q)

namespace PCEquiv
variable {C : Type u} {D : Type v} [ProjCat C] [ProjCat D]

/-- `EquivLike` instance for `PCEquiv`. -/
instance instEquivLike : EquivLike (PCEquiv C D) C D where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact BiorderedEquiv.ext (congrFun h₁)

@[ext] lemma ext {e₁ e₂ : PCEquiv C D} (h : ∀ a : C, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
/-- Underlying projection-category morphism of a `PCEquiv`. -/
def toPCHom (e : PCEquiv C D) : PCHom C D where
  toBiorderedHom := e.toBiorderedHom; map_th_obj := e.map_th_obj'; map_de_obj := e.map_de_obj'
@[simp, grind =] lemma toPCHom_apply (e : PCEquiv C D) (a : C) : e.toPCHom a = e a := rfl

private lemma vMap_inv_apply (e : PCEquiv C D) (q : SmallAlgCat.Obj D) :
    e.toBiorderedHom.toFunctor.vMap (e.toBiorderedEquiv.invEquiv.toBiorderedHom.toFunctor.vMap q) =
      q := SmallAlgCat.Obj.ext (e.toEquiv.apply_symm_apply q.1)

/-- The inverse of a projection-category isomorphism. -/
def invEquiv (e : PCEquiv C D) : PCEquiv D C where
  toBiorderedEquiv := e.toBiorderedEquiv.invEquiv
  map_th_obj' p q := SmallAlgCat.Obj.ext (e.toEquiv.injective (by
    let g := e.toBiorderedEquiv.invEquiv.toBiorderedHom.toFunctor.vMap
    change (e.toBiorderedHom.toFunctor.vMap (g (th p q))).1 =
      (e.toBiorderedHom.toFunctor.vMap (th (g p) (g q))).1
    rw [e.map_th_obj', vMap_inv_apply, vMap_inv_apply, vMap_inv_apply]))
  map_de_obj' p q := SmallAlgCat.Obj.ext (e.toEquiv.injective (by
    let g := e.toBiorderedEquiv.invEquiv.toBiorderedHom.toFunctor.vMap
    change (e.toBiorderedHom.toFunctor.vMap (g (de p q))).1 =
      (e.toBiorderedHom.toFunctor.vMap (de (g p) (g q))).1
    rw [e.map_de_obj', vMap_inv_apply, vMap_inv_apply, vMap_inv_apply]))
@[simp, grind =] lemma apply_invEquiv_apply (e : PCEquiv C D) (b : D) :
    e (e.invEquiv b) = b := e.toEquiv.apply_symm_apply b
@[simp, grind =] lemma invEquiv_apply_apply (e : PCEquiv C D) (a : C) :
    e.invEquiv (e a) = a := e.toEquiv.symm_apply_apply a
end PCEquiv

/-- The large concrete category `PCCat` of projection categories (`defn:PC`). -/
structure PCCat : Type (u + 1) where
  /-- Underlying projection category carrier type. -/ carrier : Type u
  /-- Projection category structure on `carrier`. -/ [str : ProjCat carrier]

attribute [instance] PCCat.str

namespace PCCat
/-- Coercion from `PCCat` to `Type u`. -/
instance instCoeSort : CoeSort PCCat.{u} (Type u) := ⟨PCCat.carrier⟩
attribute [coe] PCCat.carrier
/-- Bundle a `ProjCat` carrier as an object of `PCCat`. -/
abbrev of (C : Type u) [ProjCat C] : PCCat.{u} := ⟨C⟩
@[simp] lemma coe_of (C : Type u) [ProjCat C] : (of C : Type u) = C := rfl
/-- Morphisms in `PCCat.{u}` wrapping `PCHom`. -/
@[ext] structure Hom (C D : PCCat.{u}) : Type u where
  /-- Underlying projection-category morphism. -/ hom' : PCHom C D
/-- `Category` instance on `PCCat`. -/
instance instCategory : Category PCCat.{u} where
  Hom C D := Hom C D; id C := ⟨PCHom.id C⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `PCCat`. -/
instance instConcreteCategory : ConcreteCategory PCCat.{u} (PCHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract the underlying `PCHom` from a morphism in `PCCat`. -/
abbrev Hom.hom {C D : PCCat.{u}} (f : Hom C D) : PCHom C D :=
  ConcreteCategory.hom (C := PCCat.{u}) f
/-- Bundle a `PCHom` as a morphism in `PCCat`. -/
abbrev ofHom {C D : Type u} [ProjCat C] [ProjCat D] (f : PCHom C D) : of C ⟶ of D :=
  ConcreteCategory.ofHom (C := PCCat.{u}) f
@[ext] lemma ext {C D : PCCat.{u}} {f g : C ⟶ D} (w : ∀ a : C, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {C D : PCCat.{u}} {f g : C ⟶ D} (hf : f.hom = g.hom) : f = g := Hom.ext hf
@[simp, grind =] lemma hom_id {C : PCCat.{u}} : (𝟙 C : C ⟶ C).hom = PCHom.id C := rfl
@[simp, grind =] lemma hom_comp {C D E : PCCat.{u}} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma hom_ofHom {C D : Type u} [ProjCat C] [ProjCat D] (f : PCHom C D) :
    (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_hom {C D : PCCat.{u}} (f : C ⟶ D) : ofHom f.hom = f := rfl
/-- Construct an isomorphism in `PCCat.{u}` from a `PCEquiv`. -/
def isoMk {C D : PCCat.{u}} (e : PCEquiv C D) : C ≅ D where
  hom := ⟨e.toPCHom⟩; inv := ⟨e.invEquiv.toPCHom⟩
  hom_inv_id := ext e.invEquiv_apply_apply; inv_hom_id := ext e.apply_invEquiv_apply
@[simp, grind =] lemma isoMk_hom {C D : PCCat.{u}} (e : PCEquiv C D) :
    (isoMk e).hom = ⟨e.toPCHom⟩ := rfl
@[simp, grind =] lemma isoMk_inv {C D : PCCat.{u}} (e : PCEquiv C D) :
    (isoMk e).inv = ⟨e.invEquiv.toPCHom⟩ := rfl
end PCCat

section DRCProjCat
/-- The projection category `drcProjCat S` associated to a DRC-semigroup `S` (`prop:PSCS`). -/
@[instance_reducible]
def drcProjCat (S : Type u) [DRCSemigroup S] : ProjCat S where
  toWeakProjCat := drcWeakProjCat S
  thMap_rightRestrict {a} q hqa := by
    let _ := drcWeakProjCat S; funext t; apply Proj.ext
    change (@thMap S (drcWeakProjCat S) (rightRestrict a q hqa) t).1 = (th q (thMap a t)).1
    rw [catOfDRC_rightRestrict, drcWeakProjCat_thMap_val, ← mul_assoc, DRCSemigroup.r_mul_eq,
      drcProjAlg_th, drcTheta_val, drcWeakProjCat_thMap_val]
  deMap_leftRestrict p {a} hpa := by
    let _ := drcWeakProjCat S; funext t; apply Proj.ext
    change (@deMap S (drcWeakProjCat S) (leftRestrict p a hpa) t).1 = (de p (deMap a t)).1
    rw [catOfDRC_leftRestrict, drcWeakProjCat_deMap_val, mul_assoc, DRCSemigroup.d_mul_eq,
      drcProjAlg_de, drcDelta_val, drcWeakProjCat_deMap_val]

/-- Projection-category morphism between `drcProjCat S` and `drcProjCat T` (`prop:PSCS`). -/
def bPCHom {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T] (f : DRCHom S T) :
    @PCHom S T (drcProjCat S) (drcProjCat T) :=
  let _ := drcProjCat S; let _ := drcProjCat T
  { toBiorderedHom := cHom f
    map_th_obj := fun p q ↦ SmallAlgCat.Obj.ext (by
      change f (drcTheta p q).1 = (drcTheta (bPHom f p) (bPHom f q)).1
      simp only [drcTheta_val, bPHom_apply_val, f.map_r', f.map_mul'])
    map_de_obj := fun p q ↦ SmallAlgCat.Obj.ext (by
      change f (drcDelta p q).1 = (drcDelta (bPHom f p) (bPHom f q)).1
      simp only [drcDelta_val, bPHom_apply_val, f.map_d', f.map_mul']) }

@[simp, grind =] lemma bPCHom_apply {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (a : S) : bPCHom f a = f a := rfl

/-- The functor `DRCCat.{u} ⥤ PCCat.{u}` sending `S` to `drcProjCat S` (`prop:PSCS`). -/
def pcFunctor : DRCCat.{u} ⥤ PCCat.{u} where
  obj S := @PCCat.of S.carrier (drcProjCat S.carrier)
  map {S T} f := @PCCat.ofHom S.carrier T.carrier (drcProjCat S.carrier) (drcProjCat T.carrier)
    (bPCHom f.hom)
  map_id _ := PCCat.ext fun _ ↦ rfl; map_comp _ _ := PCCat.ext fun _ ↦ rfl
lemma pcFunctor_obj_carrier (S : DRCCat.{u}) : (pcFunctor.obj S : Type u) = S := rfl
@[simp, grind =] lemma pcFunctor_map_apply {S T : DRCCat.{u}} (f : S ⟶ T) (a : S) :
    (pcFunctor.map f) a = f a := rfl
end DRCProjCat

/-! ### 3. Weak chained projection categories -/

/-- An evaluation map on a projection category `C`: a biordered morphism from
`ChainCat (SmallAlgCat.Obj C)` to `C` fixing all singleton objects (`subsect:WCPC`). -/
structure EvalMap (C : Type u) [ProjCat C]
    extends BiorderedHom (ChainCat (SmallAlgCat.Obj C)) C where
  /-- Fixpoint property on singleton chains: $\varepsilon[p] = p$. -/
  map_chainOf : ∀ p : SmallAlgCat.Obj C, toFun (chainOf p) = p.1

namespace EvalMap
section EvalAPI
variable {C : Type u} [ProjCat C]

/-- `FunLike` instance for `EvalMap`. -/
instance instFunLike : FunLike (EvalMap C) (ChainCat (SmallAlgCat.Obj C)) C where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr; exact BiorderedHom.ext (congrFun h)

@[ext] lemma ext {e₁ e₂ : EvalMap C} (h : ∀ c, e₁ c = e₂ c) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp] lemma toBiorderedHom_apply (e : EvalMap C) (c : ChainCat (SmallAlgCat.Obj C)) :
    e.toBiorderedHom c = e c := rfl
@[simp, grind =] lemma map_chainOf' (e : EvalMap C) (p : SmallAlgCat.Obj C) : e (chainOf p) = p.1 :=
  e.map_chainOf p

/-- Domain of `e c` equals the initial object of the chain `c`. -/
theorem eval_dom (e : EvalMap C) (c : ChainCat (SmallAlgCat.Obj C)) :
    SmallAlgCat.dom (e c) = (chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.domObj c)).1 := by
  have hc : SmallAlgCat.dom c =
      chainOf (chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.domObj c)) :=
    (congrArg Subtype.val
      ((chainObjEquiv (SmallAlgCat.Obj C)).left_inv (SmallAlgCat.domObj c))).symm
  calc SmallAlgCat.dom (e c) = e.toBiorderedHom (SmallAlgCat.dom c) := by
        rw [e.toBiorderedHom.map_dom', e.toBiorderedHom_apply]
    _ = (chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.domObj c)).1 := by
        rw [e.toBiorderedHom_apply, hc]; exact e.map_chainOf' _

/-- Range of `e c` equals the terminal object of the chain `c`. -/
theorem eval_ran (e : EvalMap C) (c : ChainCat (SmallAlgCat.Obj C)) :
    SmallAlgCat.ran (e c) = (chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.ranObj c)).1 := by
  have hc : SmallAlgCat.ran c =
      chainOf (chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.ranObj c)) :=
    (congrArg Subtype.val
      ((chainObjEquiv (SmallAlgCat.Obj C)).left_inv (SmallAlgCat.ranObj c))).symm
  calc SmallAlgCat.ran (e c) = e.toBiorderedHom (SmallAlgCat.ran c) := by
        rw [e.toBiorderedHom.map_ran', e.toBiorderedHom_apply]
    _ = (chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.ranObj c)).1 := by
        rw [e.toBiorderedHom_apply, hc]; exact e.map_chainOf' _

/-- Domain object of `e c` equals the initial object of the chain `c`. -/
theorem eval_domObj (e : EvalMap C) (c : ChainCat (SmallAlgCat.Obj C)) :
    SmallAlgCat.domObj (e c) = chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.domObj c) :=
  SmallAlgCat.Obj.ext (e.eval_dom c)

/-- Range object of `e c` equals the terminal object of the chain `c`. -/
theorem eval_ranObj (e : EvalMap C) (c : ChainCat (SmallAlgCat.Obj C)) :
    SmallAlgCat.ranObj (e c) = chainObjEquiv (SmallAlgCat.Obj C) (SmallAlgCat.ranObj c) :=
  SmallAlgCat.Obj.ext (e.eval_ran c)

@[simp, grind =] lemma eval_chainMk_domObj (e : EvalMap C) (a : PathCat (SmallAlgCat.Obj C)) :
    SmallAlgCat.domObj (e (chainMk a)) = a.head := by
  rw [e.eval_domObj, chainObjEquiv_domObj_chainMk]
@[simp, grind =] lemma eval_chainMk_ranObj (e : EvalMap C) (a : PathCat (SmallAlgCat.Obj C)) :
    SmallAlgCat.ranObj (e (chainMk a)) = chainLast a.head a.tail := by
  rw [e.eval_ranObj, chainObjEquiv_ranObj_chainMk]

/-- Evaluation of a two-element chain `[p, q]` under `e : EvalMap C`. -/
abbrev evalPair (e : EvalMap C) {p q : SmallAlgCat.Obj C} (h : projF p q) : C := e (chainPair h)
lemma evalPair_def (e : EvalMap C) {p q : SmallAlgCat.Obj C} (h : projF p q) :
    e.evalPair h = e (chainPair h) := rfl
end EvalAPI
end EvalMap

section LemVepq
variable {C : Type u} [ProjCat C]

/-- First part of `lem:vepq`: $\varepsilon[p, p] = p$. -/
theorem eval_chainPair_self (e : EvalMap C) (p : SmallAlgCat.Obj C) :
    e (chainPair (projF_refl p)) = p.1 := by rw [chainPair_self, e.map_chainOf']

@[simp, grind =] theorem dom_eval_chainPair (e : EvalMap C) {p q : SmallAlgCat.Obj C}
    (h : projF p q) : SmallAlgCat.dom (e (chainPair h)) = p.1 := by
  change SmallAlgCat.dom (e.toBiorderedHom (chainPair h)) = p.1
  rw [← e.toBiorderedHom.map_dom', chainCat_dom_chainPair, e.toBiorderedHom_apply, e.map_chainOf']

@[simp, grind =] theorem ran_eval_chainPair (e : EvalMap C) {p q : SmallAlgCat.Obj C}
    (h : projF p q) : SmallAlgCat.ran (e (chainPair h)) = q.1 := by
  change SmallAlgCat.ran (e.toBiorderedHom (chainPair h)) = q.1
  rw [← e.toBiorderedHom.map_ran', chainCat_ran_chainPair, e.toBiorderedHom_apply, e.map_chainOf']

@[simp, grind =] theorem domObj_eval_chainPair (e : EvalMap C) {p q : SmallAlgCat.Obj C}
    (h : projF p q) : SmallAlgCat.domObj (e (chainPair h)) = p :=
  SmallAlgCat.Obj.ext (dom_eval_chainPair e h)
@[simp, grind =] theorem ranObj_eval_chainPair (e : EvalMap C) {p q : SmallAlgCat.Obj C}
    (h : projF p q) : SmallAlgCat.ranObj (e (chainPair h)) = q :=
  SmallAlgCat.Obj.ext (ran_eval_chainPair e h)

lemma paLE_of_leql_dom_eval (e : EvalMap C) {p q r : SmallAlgCat.Obj C}
    (hpq : projF p q) (hr : LeftOrderedCat.leql r.1 (SmallAlgCat.dom (e (chainPair hpq)))) :
    paLE r p :=
  (WeakProjCat.obj_le_iff_paLE r p).mp
    (obj_le_iff_leql.mpr (by rw [← dom_eval_chainPair e hpq]; exact hr))

lemma paLE_of_leqr_ran_eval (e : EvalMap C) {p q s : SmallAlgCat.Obj C}
    (hpq : projF p q) (hs : RightOrderedCat.leqr s.1 (SmallAlgCat.ran (e (chainPair hpq)))) :
    paLE s q :=
  (WeakProjCat.obj_le_iff_paLE s q).mp
    (obj_le_iff_leqr.mpr (by rw [← ran_eval_chainPair e hpq]; exact hs))

/-- Third part of `lem:vepq` (left):
${}_r\downharpoonleft \varepsilon[p, q] = \varepsilon[r, r\theta_q]$. -/
@[simp, grind =] theorem leftRestrict_evalPair (e : EvalMap C) {p q r : SmallAlgCat.Obj C}
    (hpq : projF p q) (hr : LeftOrderedCat.leql r.1 (SmallAlgCat.dom (e (chainPair hpq)))) :
    leftRestrict r (e (chainPair hpq)) hr =
      e (chainPair (projF_th_of_projF_paLE hpq (paLE_of_leql_dom_eval e hpq hr))) := by
  let r' := (chainObjEquiv (SmallAlgCat.Obj C)).symm r
  have hrp : LeftOrderedCat.leql r'.1 (SmallAlgCat.dom (chainPair hpq)) :=
    obj_le_iff_leql.mp ((chainObj_le_iff (p := r') (q := SmallAlgCat.domObj (chainPair hpq))).mpr
      (by rw [Equiv.apply_symm_apply, chainObjEquiv_domObj_chainPair]
          exact paLE_of_leql_dom_eval e hpq hr))
  refine (leftRestrict_unique hr ?_ (dom_eval_chainPair e _)).symm
  change LeftOrderedCat.leql (e.toBiorderedHom (chainPair _)) (e.toBiorderedHom (chainPair hpq))
  rw [← chainCat_leftRestrict_chainPair hpq hrp]
  exact e.toBiorderedHom.map_leql' (leftRestrict_leql hrp)

/-- Third part of `lem:vepq` (right):
$\varepsilon[p, q]\downharpoonright_s = \varepsilon[s\delta_p, s]$. -/
@[simp, grind =] theorem rightRestrict_evalPair (e : EvalMap C) {p q s : SmallAlgCat.Obj C}
    (hpq : projF p q) (hs : RightOrderedCat.leqr s.1 (SmallAlgCat.ran (e (chainPair hpq)))) :
    rightRestrict (e (chainPair hpq)) s hs =
      e (chainPair (projF_de_of_projF_paLE hpq (paLE_of_leqr_ran_eval e hpq hs))) := by
  let s' := (chainObjEquiv (SmallAlgCat.Obj C)).symm s
  have hsq : RightOrderedCat.leqr s'.1 (SmallAlgCat.ran (chainPair hpq)) :=
    obj_le_iff_leqr.mp ((chainObj_le_iff (p := s') (q := SmallAlgCat.ranObj (chainPair hpq))).mpr
      (by rw [Equiv.apply_symm_apply, chainObjEquiv_ranObj_chainPair]
          exact paLE_of_leqr_ran_eval e hpq hs))
  refine (rightRestrict_unique hs ?_ (ran_eval_chainPair e _)).symm
  change RightOrderedCat.leqr (e.toBiorderedHom (chainPair _)) (e.toBiorderedHom (chainPair hpq))
  rw [← chainCat_rightRestrict_chainPair hpq hsq]
  exact e.toBiorderedHom.map_leqr' (rightRestrict_leqr hsq)
end LemVepq

/-- A weak chained projection category (`defn:WCPC`). -/
class WeakChainedProjCat (C : Type u) extends ProjCat C where
  /-- Evaluation map from chains of objects to `C`. -/
  eval : EvalMap C

namespace WeakChainedProjCat
/-- Extensionality for `WeakChainedProjCat` structures on the same carrier `C`. -/
@[ext] theorem ext {C : Type u} {c₁ c₂ : WeakChainedProjCat C}
    (hbc : c₁.toBiorderedCat = c₂.toBiorderedCat)
    (hpa : HEq c₁.toProjAlg c₂.toProjAlg)
    (heval : HEq c₁.eval c₂.eval) : c₁ = c₂ := by
  have hp : c₁.toProjCat = c₂.toProjCat := ProjCat.ext hbc hpa
  cases c₁; cases c₂; dsimp only at hp heval; subst hp; cases heval; rfl
end WeakChainedProjCat

/-- A chained projection functor between weak chained projection categories (`defn:WCPC`). -/
structure WCPCHom (C : Type u) (D : Type v) [WeakChainedProjCat C] [WeakChainedProjCat D]
    extends PCHom C D where
  /-- Preservation of evaluation maps. -/
  map_eval : ∀ c : ChainCat (SmallAlgCat.Obj C),
    toFun (WeakChainedProjCat.eval c) = WeakChainedProjCat.eval (chainCatMap toPCHom.vPAHom c)

namespace WCPCHom
/-- Identity chained projection functor on `C`. -/
def id (C : Type u) [WeakChainedProjCat C] : WCPCHom C C where
  toPCHom := PCHom.id C; map_eval c := by rw [PCHom.vPAHom_id, chainCatMap_id]; rfl

section HomAPI
variable {C : Type u} {D : Type v} {E : Type w}
  [WeakChainedProjCat C] [WeakChainedProjCat D] [WeakChainedProjCat E]

/-- `FunLike` instance for `WCPCHom`. -/
instance instFunLike : FunLike (WCPCHom C D) C D where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr; exact PCHom.ext (congrFun h)

@[ext] lemma ext {f g : WCPCHom C D} (h : ∀ a : C, f a = g a) : f = g := DFunLike.ext f g h
@[simp] lemma toPCHom_apply (f : WCPCHom C D) (a : C) : f.toPCHom a = f a := rfl
@[simp, grind =] lemma map_dom' (f : WCPCHom C D) (a : C) :
    f (SmallAlgCat.dom a) = SmallAlgCat.dom (f a) := f.toPCHom.map_dom' a
@[simp, grind =] lemma map_ran' (f : WCPCHom C D) (a : C) :
    f (SmallAlgCat.ran a) = SmallAlgCat.ran (f a) := f.toPCHom.map_ran' a
@[simp, grind =] lemma map_comp' (f : WCPCHom C D) {a b : C}
    (h : SmallAlgCat.ran a = SmallAlgCat.dom b) :
    f (SmallAlgCat.comp a b h) = SmallAlgCat.comp (f a) (f b)
      ((f.map_ran' a).symm.trans ((congrArg f h).trans (f.map_dom' b))) :=
  f.toPCHom.map_comp' h
lemma map_th_obj' (f : WCPCHom C D) (p q : SmallAlgCat.Obj C) :
    f.toFunctor.vMap (th p q) = th (f.toFunctor.vMap p) (f.toFunctor.vMap q) :=
  f.toPCHom.map_th_obj' p q
lemma map_de_obj' (f : WCPCHom C D) (p q : SmallAlgCat.Obj C) :
    f.toFunctor.vMap (de p q) = de (f.toFunctor.vMap p) (f.toFunctor.vMap q) :=
  f.toPCHom.map_de_obj' p q
@[simp, grind =] lemma map_eval' (f : WCPCHom C D) (c : ChainCat (SmallAlgCat.Obj C)) :
    f (WeakChainedProjCat.eval c) = WeakChainedProjCat.eval (chainCatMap f.toPCHom.vPAHom c) :=
  f.map_eval c
lemma map_eval_chainMk (f : WCPCHom C D) (a : PathCat (SmallAlgCat.Obj C)) :
    f (WeakChainedProjCat.eval (chainMk a)) =
      WeakChainedProjCat.eval (chainMk (pathCatMap f.toPCHom.vPAHom a)) := by
  rw [f.map_eval', chainCatMap_chainMk]
lemma map_eval_chainPair (f : WCPCHom C D) {p q : SmallAlgCat.Obj C} (h : projF p q) :
    f (WeakChainedProjCat.eval (chainPair h)) =
      WeakChainedProjCat.eval (chainPair (f.toPCHom.vPAHom.map_projF h)) := by
  rw [f.map_eval', chainCatMap_chainPair]

/-- Composition of chained projection functors `g ∘ f`. -/
def comp (g : WCPCHom D E) (f : WCPCHom C D) : WCPCHom C E where
  toPCHom := g.toPCHom.comp f.toPCHom
  map_eval c := by
    change g (f (WeakChainedProjCat.eval c)) =
      WeakChainedProjCat.eval (chainCatMap (g.toPCHom.comp f.toPCHom).vPAHom c)
    rw [f.map_eval', g.map_eval', PCHom.vPAHom_comp, chainCatMap_comp]; rfl

@[simp, grind =] lemma id_apply (a : C) : id C a = a := rfl
@[simp, grind =] lemma comp_apply (g : WCPCHom D E) (f : WCPCHom C D) (a : C) :
    comp g f a = g (f a) := rfl
@[simp] lemma id_comp (f : WCPCHom C D) : comp (id D) f = f := rfl
@[simp] lemma comp_id (f : WCPCHom C D) : comp f (id C) = f := rfl
@[simp] lemma comp_assoc {F : Type*} [WeakChainedProjCat F] (h : WCPCHom E F)
    (g : WCPCHom D E) (f : WCPCHom C D) : comp h (comp g f) = comp (comp h g) f := rfl
end HomAPI
end WCPCHom

/-- An isomorphism of weak chained projection categories. -/
structure WCPCEquiv (C : Type u) (D : Type v) [WeakChainedProjCat C] [WeakChainedProjCat D]
    extends PCEquiv C D where
  /-- Preservation of evaluation maps. -/
  map_eval' : ∀ c : ChainCat (SmallAlgCat.Obj C),
    toEquiv (WeakChainedProjCat.eval c) =
      WeakChainedProjCat.eval (chainCatMap toPCEquiv.toPCHom.vPAHom c)

namespace WCPCEquiv
variable {C : Type u} {D : Type v} [WeakChainedProjCat C] [WeakChainedProjCat D]

/-- `EquivLike` instance for `WCPCEquiv`. -/
instance instEquivLike : EquivLike (WCPCEquiv C D) C D where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact PCEquiv.ext (congrFun h₁)

@[ext] lemma ext {e₁ e₂ : WCPCEquiv C D} (h : ∀ a : C, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying chained projection functor of a `WCPCEquiv`. -/
def toWCPCHom (e : WCPCEquiv C D) : WCPCHom C D where
  toPCHom := e.toPCEquiv.toPCHom; map_eval := e.map_eval'
@[simp, grind =] lemma toWCPCHom_apply (e : WCPCEquiv C D) (a : C) : e.toWCPCHom a = e a := rfl

/-- The inverse of a weak-chained-projection-category isomorphism. -/
def invEquiv (e : WCPCEquiv C D) : WCPCEquiv D C where
  toPCEquiv := e.toPCEquiv.invEquiv
  map_eval' c := e.toEquiv.injective (by
    have hcomp : e.toPCEquiv.toPCHom.vPAHom.comp e.toPCEquiv.invEquiv.toPCHom.vPAHom =
        PAHom.id (SmallAlgCat.Obj D) :=
      PAHom.ext fun p ↦ SmallAlgCat.Obj.ext (e.toEquiv.apply_symm_apply p.1)
    change e.toEquiv (e.toEquiv.symm (WeakChainedProjCat.eval c)) =
      e.toEquiv (WeakChainedProjCat.eval (chainCatMap e.toPCEquiv.invEquiv.toPCHom.vPAHom c))
    rw [e.toEquiv.apply_symm_apply, e.map_eval']
    change WeakChainedProjCat.eval c = WeakChainedProjCat.eval
      ((chainCatMap e.toPCEquiv.toPCHom.vPAHom).comp
        (chainCatMap e.toPCEquiv.invEquiv.toPCHom.vPAHom) c)
    rw [← chainCatMap_comp, hcomp, chainCatMap_id, BiorderedHom.id_apply])

@[simp, grind =] lemma apply_invEquiv_apply (e : WCPCEquiv C D) (b : D) :
    e (e.invEquiv b) = b := e.toEquiv.apply_symm_apply b
@[simp, grind =] lemma invEquiv_apply_apply (e : WCPCEquiv C D) (a : C) :
    e.invEquiv (e a) = a := e.toEquiv.symm_apply_apply a
end WCPCEquiv

/-- The large concrete category `WCPCCat` of weak chained projection categories (`defn:WCPC`). -/
structure WCPCCat : Type (u + 1) where
  /-- Underlying weak chained projection category carrier type. -/ carrier : Type u
  /-- Weak chained projection category structure on `carrier`. -/
  [str : WeakChainedProjCat carrier]
attribute [instance] WCPCCat.str

namespace WCPCCat
/-- Coercion from `WCPCCat` to `Type u`. -/
instance instCoeSort : CoeSort WCPCCat.{u} (Type u) := ⟨WCPCCat.carrier⟩
attribute [coe] WCPCCat.carrier
/-- Bundle a `WeakChainedProjCat` carrier as an object of `WCPCCat`. -/
abbrev of (C : Type u) [WeakChainedProjCat C] : WCPCCat.{u} := ⟨C⟩
@[simp] lemma coe_of (C : Type u) [WeakChainedProjCat C] : (of C : Type u) = C := rfl
/-- Morphisms in `WCPCCat.{u}` wrapping `WCPCHom`. -/
@[ext] structure Hom (C D : WCPCCat.{u}) : Type u where
  /-- Underlying chained projection functor. -/ hom' : WCPCHom C D
/-- `Category` instance on `WCPCCat`. -/
instance instCategory : Category WCPCCat.{u} where
  Hom C D := Hom C D; id C := ⟨WCPCHom.id C⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `WCPCCat`. -/
instance instConcreteCategory : ConcreteCategory WCPCCat.{u} (WCPCHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract the underlying `WCPCHom` from a morphism in `WCPCCat`. -/
abbrev Hom.hom {C D : WCPCCat.{u}} (f : Hom C D) : WCPCHom C D :=
  ConcreteCategory.hom (C := WCPCCat.{u}) f
/-- Bundle a `WCPCHom` as a morphism in `WCPCCat`. -/
abbrev ofHom {C D : Type u} [WeakChainedProjCat C] [WeakChainedProjCat D] (f : WCPCHom C D) :
    of C ⟶ of D := ConcreteCategory.ofHom (C := WCPCCat.{u}) f
@[ext] lemma ext {C D : WCPCCat.{u}} {f g : C ⟶ D} (w : ∀ a : C, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {C D : WCPCCat.{u}} {f g : C ⟶ D} (hf : f.hom = g.hom) : f = g := Hom.ext hf
@[simp, grind =] lemma hom_id {C : WCPCCat.{u}} : (𝟙 C : C ⟶ C).hom = WCPCHom.id C := rfl
@[simp, grind =] lemma hom_comp {C D E : WCPCCat.{u}} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma hom_ofHom {C D : Type u} [WeakChainedProjCat C] [WeakChainedProjCat D]
    (f : WCPCHom C D) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_hom {C D : WCPCCat.{u}} (f : C ⟶ D) : ofHom f.hom = f := rfl
/-- Construct an isomorphism in `WCPCCat.{u}` from a `WCPCEquiv`. -/
def isoMk {C D : WCPCCat.{u}} (e : WCPCEquiv C D) : C ≅ D where
  hom := ⟨e.toWCPCHom⟩; inv := ⟨(WCPCEquiv.invEquiv e).toWCPCHom⟩
  hom_inv_id := ext e.invEquiv_apply_apply; inv_hom_id := ext e.apply_invEquiv_apply
@[simp, grind =] lemma isoMk_hom {C D : WCPCCat.{u}} (e : WCPCEquiv C D) :
    (isoMk e).hom = ⟨e.toWCPCHom⟩ := rfl
@[simp, grind =] lemma isoMk_inv {C D : WCPCCat.{u}} (e : WCPCEquiv C D) :
    (isoMk e).inv = ⟨(WCPCEquiv.invEquiv e).toWCPCHom⟩ := rfl
end WCPCCat

section DRCEval
private lemma foldl_mul_shift_proj {S : Type u} [DRCSemigroup S] (a b : S) (ps : List (Proj S)) :
    ps.foldl (fun x (q : Proj S) ↦ x * q.1) (a * b) =
      a * ps.foldl (fun x (q : Proj S) ↦ x * q.1) b := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, mul_assoc]; exact ih (b * p.1)

private lemma foldl_leftRestrictTail {S : Type u} [DRCSemigroup S] (q p : Proj S)
    (hq : @paLE (Proj S) (drcProjAlg S) q p) (ps : List (Proj S)) :
    (@leftRestrictTail (Proj S) (drcProjAlg S) q ps).foldl (fun x (r : Proj S) ↦ x * r.1) q.1 =
      q.1 * (ps.foldl (fun x (r : Proj S) ↦ x * r.1) p.1) := by
  let _ := drcProjAlg S
  induction ps generalizing q p with
  | nil => exact (projLE_iff_mul_left q.2 p.2).mp ((drcProjAlg_paLE_iff q p).mp hq)
  | cons p₂ ps ih =>
    have hqp := ((projLE_iff_mul_left q.2 p.2).mp ((drcProjAlg_paLE_iff q p).mp hq)).symm
    have hqmul : q.1 * (th p₂ q).1 = q.1 * p₂.1 := by
      rw [drcProjAlg_th, drcTheta_val]
      calc q.1 * DRCSemigroup.r (q.1 * p₂.1)
          = q.1 * (p₂.1 * DRCSemigroup.r (q.1 * p₂.1)) := by rw [← (r_mul_proj p₂.2 q.1).1]
        _ = (q.1 * p₂.1) * DRCSemigroup.r (q.1 * p₂.1) := (mul_assoc _ _ _).symm
        _ = q.1 * p₂.1 := DRCSemigroup.mul_r _
    simp only [leftRestrictTail_cons, List.foldl_cons]
    rw [foldl_mul_shift_proj q.1 (th p₂ q).1, ih (th p₂ q) p₂ (th_paLE p₂ q),
      ← mul_assoc, hqmul, mul_assoc, ← foldl_mul_shift_proj p₂.1 p₂.1 ps, p₂.mul_self,
      ← foldl_mul_shift_proj q.1 (p.1 * p₂.1) ps, ← mul_assoc, hqp, foldl_mul_shift_proj]

private lemma foldl_rightRestrictPair {S : Type u} [DRCSemigroup S] (r p₁ : Proj S)
    (ps : List (Proj S)) (hr : @paLE (Proj S) (drcProjAlg S) r (chainLast p₁ ps)) :
    (@rightRestrictPair (Proj S) (drcProjAlg S) r p₁ ps).2.foldl
        (fun x (q : Proj S) ↦ x * q.1)
        (@rightRestrictPair (Proj S) (drcProjAlg S) r p₁ ps).1.1 =
      (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) * r.1 := by
  let _ := drcProjAlg S
  induction ps generalizing p₁ with
  | nil => exact (projLE_iff_mul_right r.2 p₁.2).mp ((drcProjAlg_paLE_iff r p₁).mp hr)
  | cons p₂ ps ih =>
    rw [chainLast_cons] at hr; simp only [rightRestrictPair_cons, List.foldl_cons]
    set res := rightRestrictPair r p₂ ps
    have hpmul : (de p₁ res.1).1 * res.1.1 = p₁.1 * res.1.1 := by
      rw [drcProjAlg_de, drcDelta_val]
      calc DRCSemigroup.d (p₁.1 * res.1.1) * res.1.1
          = (DRCSemigroup.d (p₁.1 * res.1.1) * p₁.1) * res.1.1 := by rw [← (d_proj_mul p₁.2 _).2]
        _ = DRCSemigroup.d (p₁.1 * res.1.1) * (p₁.1 * res.1.1) := mul_assoc _ _ _
        _ = p₁.1 * res.1.1 := DRCSemigroup.d_mul _
    rw [hpmul, foldl_mul_shift_proj, ih p₂ hr, ← mul_assoc, ← foldl_mul_shift_proj]

/-- Canonical evaluation map $\varepsilon(S) : \mathcal{C}(\mathbf{P}(S)) \to \mathcal{C}(S)$
sending $[p_1, \ldots, p_k]$ to $p_1 \cdots p_k$ (`lem:veS`, `\eqref{eq:Dp1k}`). -/
noncomputable def drcEval (S : Type u) [DRCSemigroup S] : @EvalMap S (drcProjCat S) :=
  let _ := drcProjAlg S; let _ := drcProjCat S
  let pathHom : @BiorderedHom (@PathCat (Proj S) (drcProjAlg S)) S
      (@PathCat.instBiorderedCat (Proj S) (drcProjAlg S)) (catOfDRC S) :=
    { toFun := fun a ↦ a.tail.foldl (fun x (q : Proj S) ↦ x * q.1) a.head.1
      map_dom := fun a ↦ by
        rw [pathCat_dom, PathCat.tail_singleton, List.foldl_nil, PathCat.head_singleton,
          catOfDRC_dom]; exact (d_foldl_proj_of_isProjChain a.chain).symm
      map_ran := fun a ↦ by
        rw [pathCat_ran, PathCat.tail_singleton, List.foldl_nil, PathCat.head_singleton,
          catOfDRC_ran]; exact (r_foldl_proj_of_isProjChain a.chain).symm
      map_comp := fun {a b} h ↦ by
        have hran : DRCSemigroup.r (a.tail.foldl (fun x (q : Proj S) ↦ x * q.1) a.head.1) =
            b.head.1 :=
          (r_foldl_proj_of_isProjChain a.chain).trans
            (congrArg Subtype.val (congrArg PathCat.head h))
        change (a.tail ++ b.tail).foldl (fun x (q : Proj S) ↦ x * q.1) a.head.1 = _
        rw [catOfDRC_comp, List.foldl_append, ← foldl_mul_shift_proj, ← hran, DRCSemigroup.mul_r]
      map_leql := fun {a b} hab ↦ by
        obtain ⟨hpa, htail⟩ := pathCat_leql_iff.mp hab
        refine catOfDRC_leql_iff.mpr ⟨?_, ?_⟩
        · rw [d_foldl_proj_of_isProjChain a.chain, d_foldl_proj_of_isProjChain b.chain]
          exact (drcProjAlg_paLE_iff a.head b.head).mp hpa
        · rw [d_foldl_proj_of_isProjChain a.chain, htail]
          exact foldl_leftRestrictTail a.head b.head hpa b.tail
      map_leqr := fun {a b} hab ↦ by
        obtain ⟨hr, hpair⟩ := pathCat_leqr_iff.mp hab
        refine catOfDRC_leqr_iff.mpr ⟨?_, ?_⟩
        · rw [r_foldl_proj_of_isProjChain a.chain, r_foldl_proj_of_isProjChain b.chain]
          exact (drcProjAlg_paLE_iff (chainLast a.head a.tail) (chainLast b.head b.tail)).mp hr
        · rw [r_foldl_proj_of_isProjChain a.chain]
          set lst := chainLast a.head a.tail
          have h1 : a.head = (rightRestrictPair lst b.head b.tail).1 := congrArg Prod.fst hpair
          have h2 : a.tail = (rightRestrictPair lst b.head b.tail).2 := congrArg Prod.snd hpair
          conv_lhs => rw [h1, h2]
          exact foldl_rightRestrictPair lst b.head b.tail hr }
  { toBiorderedHom :=
      @ChainCat.liftBiorderedHom (Proj S) (drcProjAlg S) S (catOfDRC S) pathHom (fun p ↦ p.mul_self)
    map_chainOf := fun _ ↦ rfl }

@[simp, grind =] theorem drcEval_chainMk {S : Type u} [DRCSemigroup S]
    (a : @PathCat (Proj S) (drcProjAlg S)) :
    drcEval S (@chainMk (Proj S) (drcProjAlg S) a) =
      (@PathCat.tail (Proj S) (drcProjAlg S) a).foldl (fun x (q : Proj S) ↦ x * q.1)
        (@PathCat.head (Proj S) (drcProjAlg S) a).1 := rfl
@[simp, grind =] theorem drcEval_chainPair {S : Type u} [DRCSemigroup S]
    {p q : Proj S} (h : @projF (Proj S) (drcProjAlg S) p q) :
    drcEval S (@chainPair (Proj S) (drcProjAlg S) p q h) = p.1 * q.1 := rfl

/-- The weak chained projection category $(\mathbf{P}(S), \mathcal{C}(S), \varepsilon(S))$ of a
DRC-semigroup `S` (`prop:PSCSveS`). -/
@[instance_reducible]
noncomputable def drcWeakChainedProjCat (S : Type u) [DRCSemigroup S] :
    WeakChainedProjCat S where
  toProjCat := drcProjCat S; eval := drcEval S

private lemma foldl_map_drcHom {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (x : S) (ps : List (Proj S)) :
    f (ps.foldl (fun y (q : Proj S) ↦ y * q.1) x) =
      (ps.map (bPHom f)).foldl (fun y (q : Proj T) ↦ y * q.1) (f x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons q ps ih => simp only [List.foldl_cons, List.map_cons, f.map_mul', bPHom_apply_val, ih]

/-- Chained projection functor between `drcWeakChainedProjCat S` and `drcWeakChainedProjCat T`
induced by `f : DRCHom S T` (`prop:PSCSveS`). -/
noncomputable def bWCPCHom {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) : @WCPCHom S T (drcWeakChainedProjCat S) (drcWeakChainedProjCat T) :=
  let _ := drcWeakChainedProjCat S; let _ := drcWeakChainedProjCat T
  { toPCHom := bPCHom f
    map_eval := fun c ↦ Quotient.inductionOn c fun a ↦ by
      have hv : (bPCHom f).vPAHom = bPHom f := PAHom.ext fun _ ↦ rfl
      change f (drcEval S (@chainMk (Proj S) (drcProjAlg S) a)) =
        drcEval T (chainCatMap (bPCHom f).vPAHom (@chainMk (Proj S) (drcProjAlg S) a))
      rw [hv, chainCatMap_chainMk, drcEval_chainMk, drcEval_chainMk, pathCatMap_head,
        pathCatMap_tail, bPHom_apply_val, foldl_map_drcHom] }

@[simp, grind =] lemma bWCPCHom_apply {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (a : S) : bWCPCHom f a = f a := rfl

/-- The functor `DRCCat.{u} ⥤ WCPCCat.{u}` sending `S` to `drcWeakChainedProjCat S`
(`prop:PSCSveS`). -/
noncomputable def wcpcFunctor : DRCCat.{u} ⥤ WCPCCat.{u} where
  obj S := @WCPCCat.of S.carrier (drcWeakChainedProjCat S.carrier)
  map {S T} f := @WCPCCat.ofHom S.carrier T.carrier (drcWeakChainedProjCat S.carrier)
    (drcWeakChainedProjCat T.carrier) (bWCPCHom f.hom)
  map_id _ := WCPCCat.ext fun _ ↦ rfl; map_comp _ _ := WCPCCat.ext fun _ ↦ rfl
lemma wcpcFunctor_obj_carrier (S : DRCCat.{u}) : (wcpcFunctor.obj S : Type u) = S := rfl
@[simp, grind =] lemma wcpcFunctor_map_apply {S T : DRCCat.{u}} (f : S ⟶ T) (a : S) :
    (wcpcFunctor.map f) a = f a := rfl
end DRCEval

/-! ### 4. Chained projection categories -/

section DefnEfAndLemEf
variable {C : Type u} [WeakProjCat C]

/-- $e(p, b, s) = s\Delta_b \delta_p$ (`\eqref{eq:ef}`). -/
noncomputable def projE (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.Obj C := de p (deMap b s)
/-- $e_1(p, b, s) = s\Delta_b \delta_{p\theta_q}$ where $q = \mathbf{d}(b)$ (`\eqref{eq:ef}`). -/
noncomputable def projE1 (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.Obj C := de (th (SmallAlgCat.domObj b) p) (deMap b s)
/-- $e_2(p, b, s) = p\theta_{s\Delta_b}$ (`\eqref{eq:ef}`). -/
noncomputable def projE2 (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.Obj C := th (deMap b s) p
/-- $f_1(p, b, s) = s\delta_{p\Theta_b}$ (`\eqref{eq:ef}`). -/
noncomputable def projF1 (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.Obj C := de (thMap b p) s
/-- $f_2(p, b, s) = p\Theta_b \theta_{s\delta_r}$ where $r = \mathbf{r}(b)$ (`\eqref{eq:ef}`). -/
noncomputable def projF2 (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.Obj C := th (de (SmallAlgCat.ranObj b) s) (thMap b p)
/-- $f(p, b, s) = p\Theta_b \theta_s$ (`\eqref{eq:ef}`). -/
noncomputable def projFFinal (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.Obj C := th s (thMap b p)

lemma projE_def (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projE p b s = de p (deMap b s) := rfl
lemma projE1_def (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projE1 p b s = de (th (SmallAlgCat.domObj b) p) (deMap b s) := rfl
lemma projE2_def (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projE2 p b s = th (deMap b s) p := rfl
lemma projF1_def (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF1 p b s = de (thMap b p) s := rfl
lemma projF2_def (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF2 p b s = th (de (SmallAlgCat.ranObj b) s) (thMap b p) := rfl
lemma projFFinal_def (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projFFinal p b s = th s (thMap b p) := rfl

lemma projE_le (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) : projE p b s ≤ p :=
  (WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE p (deMap b s))
lemma projE1_le (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projE1 p b s ≤ SmallAlgCat.domObj b :=
  ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _)).trans
    ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _))
lemma projE2_le_deMap (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projE2 p b s ≤ deMap b s := (WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _)
lemma projE2_le (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projE2 p b s ≤ SmallAlgCat.domObj b := (projE2_le_deMap p b s).trans (deMap_le_domObj b s)
lemma projFFinal_le (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projFFinal p b s ≤ s := (WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE s (thMap b p))
lemma projF1_le_thMap (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF1 p b s ≤ thMap b p := (WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _)
lemma projF1_le (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF1 p b s ≤ SmallAlgCat.ranObj b := (projF1_le_thMap p b s).trans (thMap_le_ranObj b p)
lemma projF2_le (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF2 p b s ≤ SmallAlgCat.ranObj b :=
  ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _)).trans
    ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _))

/-- Part (ii) of `lem:ef` ($e \mathrel{\mathcal{F}} e_1$). -/
theorem projF_projE_projE1 (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF (projE p b s) (projE1 p b s) := by
  let q := SmallAlgCat.domObj b
  have hrel := projF_de_of_projF_paLE (projF_de_th p q) (de_paLE (th q p) (deMap b s))
  have heq : de (de p q) (de (th q p) (deMap b s)) = projE p b s := by
    rw [← Function.comp_apply (f := de (de p q)) (g := de (th q p)) (x := deMap b s),
      ← de_comp_eq_de_de_th p q, Function.comp_apply, de_domObj_deMap b s, projE_def]
  rwa [heq] at hrel

/-- Part (ii) of `lem:ef` ($e \mathrel{\mathcal{F}} e_2$). -/
theorem projF_projE_projE2 (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF (projE p b s) (projE2 p b s) := projF_de_th p (deMap b s)
/-- Part (v) of `lem:ef` ($f_1 \mathrel{\mathcal{F}} f$). -/
theorem projF_projF1_projFFinal (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF (projF1 p b s) (projFFinal p b s) := projF_de_th (thMap b p) s

/-- Part (v) of `lem:ef` ($f_2 \mathrel{\mathcal{F}} f$). -/
theorem projF_projF2_projFFinal (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    projF (projF2 p b s) (projFFinal p b s) := by
  let r := SmallAlgCat.ranObj b
  have hrel := projF_th_of_projF_paLE (projF_de_th r s) (th_paLE (de r s) (thMap b p))
  have heq : th (th s r) (th (de r s) (thMap b p)) = projFFinal p b s := by
    rw [← Function.comp_apply (f := th (th s r)) (g := th (de r s)) (x := thMap b p),
      ← th_comp_eq_th_de_th r s, Function.comp_apply, th_ranObj_thMap b p, projFFinal_def]
  rwa [heq] at hrel
end DefnEfAndLemEf

section LemEfRestrict
variable {C : Type u} [ProjCat C]

lemma leql_th_domObj (p : SmallAlgCat.Obj C) (b : C) :
    LeftOrderedCat.leql (th (SmallAlgCat.domObj b) p).1 (SmallAlgCat.dom b) :=
  obj_le_iff_leql.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _))
lemma ranObj_leftRestrict_th_domObj (p : SmallAlgCat.Obj C) (b : C) :
    SmallAlgCat.ranObj (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b)) =
      thMap b p := rfl
lemma leqr_projF1_ran_leftRestrict (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    RightOrderedCat.leqr (projF1 p b s).1
      (SmallAlgCat.ran (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))) := by
  change RightOrderedCat.leqr (projF1 p b s).1
    (SmallAlgCat.ranObj (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))).1
  rw [← obj_le_iff_leqr, ranObj_leftRestrict_th_domObj]; exact projF1_le_thMap p b s

/-- Part (iii) of `lem:ef`:
$e_1 = \mathbf{d}(({}_{p\theta_q}\downharpoonleft b)\downharpoonright_{f_1})$. -/
theorem projE1_eq_domObj_rightRestrict_leftRestrict (p : SmallAlgCat.Obj C) (b : C)
    (s : SmallAlgCat.Obj C) :
    projE1 p b s = SmallAlgCat.domObj (rightRestrict
      (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))
      (projF1 p b s) (leqr_projF1_ran_leftRestrict p b s)) := by
  let b' := leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b)
  have h1 : SmallAlgCat.domObj (rightRestrict b' (projF1 p b s)
      (leqr_projF1_ran_leftRestrict p b s)) =
      (vdMap b' ⟨projF1 p b s,
        Set.mem_Iic.mpr (obj_le_iff_leqr.mpr (leqr_projF1_ran_leftRestrict p b s))⟩).1 := rfl
  have h2 : (⟨projF1 p b s,
      Set.mem_Iic.mpr (obj_le_iff_leqr.mpr (leqr_projF1_ran_leftRestrict p b s))⟩ :
      Set.Iic (SmallAlgCat.ranObj b')) = ⟨de (SmallAlgCat.ranObj b') s,
      Set.mem_Iic.mpr ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _))⟩ :=
    Subtype.ext (by dsimp only; rw [ranObj_leftRestrict_th_domObj, projF1_def])
  rw [h1, h2, ← deMap_def, ProjCat.deMap_leftRestrict_apply, projE1_def]

lemma leqr_de_ranObj (b : C) (s : SmallAlgCat.Obj C) :
    RightOrderedCat.leqr (de (SmallAlgCat.ranObj b) s).1 (SmallAlgCat.ran b) :=
  obj_le_iff_leqr.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _))
lemma domObj_rightRestrict_de_ranObj (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.domObj (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s)) =
      deMap b s := rfl
lemma leql_projE2_dom_rightRestrict (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    LeftOrderedCat.leql (projE2 p b s).1
      (SmallAlgCat.dom (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))) := by
  change LeftOrderedCat.leql (projE2 p b s).1
    (SmallAlgCat.domObj (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))).1
  rw [← obj_le_iff_leql, domObj_rightRestrict_de_ranObj]; exact projE2_le_deMap p b s

/-- Part (vi) of `lem:ef`:
$f_2 = \mathbf{r}({}_{e_2}\downharpoonleft(b\downharpoonright_{s\delta_r}))$. -/
theorem projF2_eq_ranObj_leftRestrict_rightRestrict (p : SmallAlgCat.Obj C) (b : C)
    (s : SmallAlgCat.Obj C) :
    projF2 p b s = SmallAlgCat.ranObj (leftRestrict (projE2 p b s)
      (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))
      (leql_projE2_dom_rightRestrict p b s)) := by
  let b'' := rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s)
  have h1 : SmallAlgCat.ranObj (leftRestrict (projE2 p b s) b''
      (leql_projE2_dom_rightRestrict p b s)) =
      (vtMap b'' ⟨projE2 p b s,
        Set.mem_Iic.mpr (obj_le_iff_leql.mpr (leql_projE2_dom_rightRestrict p b s))⟩).1 := rfl
  have h2 : (⟨projE2 p b s,
      Set.mem_Iic.mpr (obj_le_iff_leql.mpr (leql_projE2_dom_rightRestrict p b s))⟩ :
      Set.Iic (SmallAlgCat.domObj b'')) = ⟨th (SmallAlgCat.domObj b'') p,
      Set.mem_Iic.mpr ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _))⟩ :=
    Subtype.ext (by dsimp only; rw [domObj_rightRestrict_de_ranObj, projE2_def])
  rw [h1, h2, ← thMap_def, ProjCat.thMap_rightRestrict_apply, projF2_def]
end LemEfRestrict

section LamRho
variable {C : Type u} [WeakChainedProjCat C]

/-- Upper-path morphism $\lambda(p, b, s)$ (`\eqref{eq:lamrho}`). -/
noncomputable def lamMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) : C :=
  let b' := rightRestrict (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))
    (projF1 p b s) (leqr_projF1_ran_leftRestrict p b s)
  let step1 := SmallAlgCat.comp
    (WeakChainedProjCat.eval (chainPair (projF_projE_projE1 p b s))) b'
    ((ran_eval_chainPair WeakChainedProjCat.eval (projF_projE_projE1 p b s)).trans
      (congrArg Subtype.val (projE1_eq_domObj_rightRestrict_leftRestrict p b s)))
  SmallAlgCat.comp step1 (WeakChainedProjCat.eval (chainPair (projF_projF1_projFFinal p b s)))
    ((SmallAlgCat.ran_comp _).trans ((rightRestrict_ran _).trans
      (dom_eval_chainPair WeakChainedProjCat.eval (projF_projF1_projFFinal p b s)).symm))

/-- Lower-path morphism $\rho(p, b, s)$ (`\eqref{eq:lamrho}`). -/
noncomputable def rhoMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) : C :=
  let b'' := leftRestrict (projE2 p b s)
    (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))
    (leql_projE2_dom_rightRestrict p b s)
  let step1 := SmallAlgCat.comp
    (WeakChainedProjCat.eval (chainPair (projF_projE_projE2 p b s))) b''
    ((ran_eval_chainPair WeakChainedProjCat.eval (projF_projE_projE2 p b s)).trans
      (leftRestrict_dom _).symm)
  SmallAlgCat.comp step1 (WeakChainedProjCat.eval (chainPair (projF_projF2_projFFinal p b s)))
    ((SmallAlgCat.ran_comp _).trans
      ((congrArg Subtype.val (projF2_eq_ranObj_leftRestrict_rightRestrict p b s).symm).trans
        (dom_eval_chainPair WeakChainedProjCat.eval (projF_projF2_projFFinal p b s)).symm))

@[simp, grind =] lemma dom_lamMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.dom (lamMor p b s) = (projE p b s).1 := by
  dsimp only [lamMor]; rw [SmallAlgCat.dom_comp, SmallAlgCat.dom_comp, dom_eval_chainPair]
@[simp, grind =] lemma ran_lamMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.ran (lamMor p b s) = (projFFinal p b s).1 := by
  dsimp only [lamMor]; rw [SmallAlgCat.ran_comp, ran_eval_chainPair]
@[simp, grind =] lemma domObj_lamMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.domObj (lamMor p b s) = projE p b s := SmallAlgCat.Obj.ext (dom_lamMor p b s)
@[simp, grind =] lemma ranObj_lamMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.ranObj (lamMor p b s) = projFFinal p b s := SmallAlgCat.Obj.ext (ran_lamMor p b s)
@[simp, grind =] lemma dom_rhoMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.dom (rhoMor p b s) = (projE p b s).1 := by
  dsimp only [rhoMor]; rw [SmallAlgCat.dom_comp, SmallAlgCat.dom_comp, dom_eval_chainPair]
@[simp, grind =] lemma ran_rhoMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.ran (rhoMor p b s) = (projFFinal p b s).1 := by
  dsimp only [rhoMor]; rw [SmallAlgCat.ran_comp, ran_eval_chainPair]
@[simp, grind =] lemma domObj_rhoMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.domObj (rhoMor p b s) = projE p b s := SmallAlgCat.Obj.ext (dom_rhoMor p b s)
@[simp, grind =] lemma ranObj_rhoMor (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C) :
    SmallAlgCat.ranObj (rhoMor p b s) = projFFinal p b s := SmallAlgCat.Obj.ext (ran_rhoMor p b s)
end LamRho

/-- A chained projection category: a weak chained projection category `C` satisfying `(C2)`:
$\lambda(p, b, s) = \rho(p, b, s)$ (`defn:CPC`). -/
class ChainedProjCat (C : Type u) extends WeakChainedProjCat C where
  /-- Axiom `(C2)`: $\lambda(p, b, s) = \rho(p, b, s)$. -/
  lam_eq_rho : ∀ (p : SmallAlgCat.Obj C) (b : C) (s : SmallAlgCat.Obj C),
    lamMor p b s = rhoMor p b s

namespace ChainedProjCat
/-- Extensionality for `ChainedProjCat` structures on the same carrier `C`. -/
@[ext] theorem ext {C : Type u} {c₁ c₂ : ChainedProjCat C}
    (hbc : c₁.toBiorderedCat = c₂.toBiorderedCat)
    (hpa : HEq c₁.toProjAlg c₂.toProjAlg)
    (heval : HEq c₁.eval c₂.eval) : c₁ = c₂ := by
  have hw : c₁.toWeakChainedProjCat = c₂.toWeakChainedProjCat :=
    WeakChainedProjCat.ext hbc hpa heval
  cases c₁; cases c₂; dsimp only at hw; subst hw; rfl

/-- Extensionality for `ChainedProjCat` structures sharing a given `BiorderedCat` instance. -/
theorem ext_of_biorderedCat {C : Type u} [bc : BiorderedCat C] {c₁ c₂ : ChainedProjCat C}
    (hpa : HEq c₁.toProjAlg c₂.toProjAlg)
    (heval : HEq c₁.eval c₂.eval)
    (h₁ : c₁.toBiorderedCat = bc := by rfl)
    (h₂ : c₂.toBiorderedCat = bc := by rfl) : c₁ = c₂ :=
  ext (h₁.trans h₂.symm) hpa heval
end ChainedProjCat

/-- Morphisms of chained projection categories are chained projection functors (`defn:CPC`). -/
abbrev CPCHom (C : Type u) (D : Type v) [ChainedProjCat C] [ChainedProjCat D] : Type (max u v) :=
  WCPCHom C D

/-- Isomorphisms of chained projection categories. -/
abbrev CPCEquiv (C : Type u) (D : Type v) [ChainedProjCat C] [ChainedProjCat D] : Type (max u v) :=
  WCPCEquiv C D

/-- The large concrete category `CPCCat` of chained projection categories (`defn:CPC`). -/
structure CPCCat : Type (u + 1) where
  /-- Underlying chained projection category carrier type. -/ carrier : Type u
  /-- Chained projection category structure on `carrier`. -/ [str : ChainedProjCat carrier]

attribute [instance] CPCCat.str

namespace CPCCat
/-- Coercion from `CPCCat` to `Type u`. -/
instance instCoeSort : CoeSort CPCCat.{u} (Type u) := ⟨CPCCat.carrier⟩
attribute [coe] CPCCat.carrier
/-- Bundle a `ChainedProjCat` carrier as an object of `CPCCat`. -/
abbrev of (C : Type u) [ChainedProjCat C] : CPCCat.{u} := ⟨C⟩
@[simp] lemma coe_of (C : Type u) [ChainedProjCat C] : (of C : Type u) = C := rfl
/-- Morphisms in `CPCCat.{u}` wrapping `CPCHom`. -/
@[ext] structure Hom (C D : CPCCat.{u}) : Type u where
  /-- Underlying chained projection functor. -/ hom' : CPCHom C D
/-- `Category` instance on `CPCCat`. -/
instance instCategory : Category CPCCat.{u} where
  Hom C D := Hom C D; id C := ⟨WCPCHom.id C⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `CPCCat`. -/
instance instConcreteCategory : ConcreteCategory CPCCat.{u} (CPCHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract the underlying `CPCHom` from a morphism in `CPCCat`. -/
abbrev Hom.hom {C D : CPCCat.{u}} (f : Hom C D) : CPCHom C D :=
  ConcreteCategory.hom (C := CPCCat.{u}) f
/-- Bundle a `CPCHom` as a morphism in `CPCCat`. -/
abbrev ofHom {C D : Type u} [ChainedProjCat C] [ChainedProjCat D] (f : CPCHom C D) :
    of C ⟶ of D := ConcreteCategory.ofHom (C := CPCCat.{u}) f
@[ext] lemma ext {C D : CPCCat.{u}} {f g : C ⟶ D} (w : ∀ a : C, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {C D : CPCCat.{u}} {f g : C ⟶ D} (hf : f.hom = g.hom) : f = g := Hom.ext hf
@[simp, grind =] lemma hom_id {C : CPCCat.{u}} : (𝟙 C : C ⟶ C).hom = WCPCHom.id C := rfl
@[simp, grind =] lemma hom_comp {C D E : CPCCat.{u}} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma hom_ofHom {C D : Type u} [ChainedProjCat C] [ChainedProjCat D]
    (f : CPCHom C D) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_hom {C D : CPCCat.{u}} (f : C ⟶ D) : ofHom f.hom = f := rfl
/-- Construct an isomorphism in `CPCCat.{u}` from a `CPCEquiv`. -/
def isoMk {C D : CPCCat.{u}} (e : CPCEquiv C D) : C ≅ D where
  hom := ⟨e.toWCPCHom⟩; inv := ⟨(WCPCEquiv.invEquiv e).toWCPCHom⟩
  hom_inv_id := ext e.invEquiv_apply_apply; inv_hom_id := ext e.apply_invEquiv_apply
@[simp, grind =] lemma isoMk_hom {C D : CPCCat.{u}} (e : CPCEquiv C D) :
    (isoMk e).hom = ⟨e.toWCPCHom⟩ := rfl
@[simp, grind =] lemma isoMk_inv {C D : CPCCat.{u}} (e : CPCEquiv C D) :
    (isoMk e).inv = ⟨(WCPCEquiv.invEquiv e).toWCPCHom⟩ := rfl
end CPCCat

/-- Forgetful inclusion functor `CPCCat.{u} ⥤ WCPCCat.{u}` (`defn:CPC`). -/
def cpcToWCPCFunctor : CPCCat.{u} ⥤ WCPCCat.{u} where
  obj C := WCPCCat.of C; map f := WCPCCat.ofHom f.hom; map_id _ := rfl; map_comp _ _ := rfl

/-- `cpcToWCPCFunctor` is fully faithful (`defn:CPC`). -/
def cpcToWCPCFullyFaithful : cpcToWCPCFunctor.{u}.FullyFaithful where
  preimage f := CPCCat.ofHom f.hom; map_preimage _ := rfl; preimage_map _ := rfl

/-- `cpcToWCPCFunctor` is full. -/
instance instFullCpcToWCPCFunctor : cpcToWCPCFunctor.{u}.Full := cpcToWCPCFullyFaithful.full
/-- `cpcToWCPCFunctor` is faithful. -/
instance instFaithfulCpcToWCPCFunctor : cpcToWCPCFunctor.{u}.Faithful :=
  cpcToWCPCFullyFaithful.faithful

section DRCChainedProjCat
section Formulas
variable {S : Type u} [DRCSemigroup S]

private lemma drc_projE_mul_left (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcWeakChainedProjCat S
    (projE p b s).1 = (projE p b s).1 * p.1 :=
  let _ := drcWeakChainedProjCat S
  (projLE_iff_mul_left (projE p b s).2 p.2).mp
    ((drcProjAlg_paLE_iff (projE p b s) p).mp (de_paLE p (deMap b s)))

private lemma drc_s_mul_projFFinal (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcWeakChainedProjCat S
    (projFFinal p b s).1 = s.1 * (projFFinal p b s).1 :=
  let _ := drcWeakChainedProjCat S
  (projLE_iff_mul_right (projFFinal p b s).2 s.2).mp
    ((drcProjAlg_paLE_iff (projFFinal p b s) s).mp (th_paLE s (thMap b p)))

/-- Explicit formula for `lamMor` in `drcWeakChainedProjCat S` (`\eqref{eq:ebf}`):
$\lambda(p, b, s) = e(p, b, s) \cdot b \cdot f(p, b, s)$. -/
theorem drc_lamMor_eq (p : Proj S) (b : S) (s : Proj S) :
    @lamMor S (drcWeakChainedProjCat S) p b s =
      (@projE S (drcWeakChainedProjCat S).toWeakProjCat p b s).1 * b *
        (@projFFinal S (drcWeakChainedProjCat S).toWeakProjCat p b s).1 := by
  let _ := drcWeakChainedProjCat S
  set e := projE p b s; set e1 := projE1 p b s; set f1 := projF1 p b s; set f := projFFinal p b s
  set b' := rightRestrict (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))
    f1 (leqr_projF1_ran_leftRestrict p b s)
  have hlam : lamMor p b s = (e.1 * e1.1) * b' * (f1.1 * f.1) := by
    dsimp only [lamMor]; rw [catOfDRC_comp, catOfDRC_comp]
    change (drcEval S (chainPair _) * b') * drcEval S (chainPair _) = _
    rw [drcEval_chainPair, drcEval_chainPair]
  have hb'_eq : e1.1 * b' * f1.1 = b' := by
    have hd : DRCSemigroup.d b' = e1.1 := by
      rw [← catOfDRC_dom b']
      exact congrArg Subtype.val (projE1_eq_domObj_rightRestrict_leftRestrict p b s).symm
    have hr : DRCSemigroup.r b' = f1.1 := by rw [← catOfDRC_ran b']; exact rightRestrict_ran _
    rw [← hd, DRCSemigroup.d_mul, ← hr, DRCSemigroup.mul_r]
  have hb'_mul : b' = (th (SmallAlgCat.domObj b) p).1 * b * f1.1 := by
    dsimp only [b']; rw [catOfDRC_rightRestrict, catOfDRC_leftRestrict]
  have hep : e.1 = e.1 * p.1 := drc_projE_mul_left p b s
  have hfs : f.1 = s.1 * f.1 := drc_s_mul_projFFinal p b s
  have heb' : e.1 * ((th (SmallAlgCat.domObj b) p).1 * b) = e.1 * b := by
    rw [drcProjAlg_th, drcTheta_val, SmallAlgCat.domObj_val, catOfDRC_dom]
    calc e.1 * (DRCSemigroup.r (p.1 * DRCSemigroup.d b) * b)
        = (e.1 * p.1) * ((DRCSemigroup.d b * DRCSemigroup.r (p.1 * DRCSemigroup.d b)) * b) := by
          rw [← hep, ← (r_mul_proj (d_mem_projSet b) p.1).1]
      _ = e.1 * (((p.1 * DRCSemigroup.d b) * DRCSemigroup.r (p.1 * DRCSemigroup.d b)) * b) := by
          simp only [mul_assoc]
      _ = (e.1 * p.1) * (DRCSemigroup.d b * b) := by rw [DRCSemigroup.mul_r]; simp only [mul_assoc]
      _ = e.1 * b := by rw [DRCSemigroup.d_mul, ← hep]
  have hf1f : f1.1 * f.1 = DRCSemigroup.r (p.1 * b) * f.1 := by
    have hf1 : f1.1 = DRCSemigroup.d (DRCSemigroup.r (p.1 * b) * s.1) := by
      change (de (thMap b p) s).1 = _; rw [drcProjAlg_de, drcDelta_val, drcWeakProjCat_thMap_val]
    rw [hf1]
    calc DRCSemigroup.d (DRCSemigroup.r (p.1 * b) * s.1) * f.1
        = (DRCSemigroup.d (DRCSemigroup.r (p.1 * b) * s.1) * DRCSemigroup.r (p.1 * b)) *
            (s.1 * f.1) := by rw [← (d_proj_mul (r_mem_projSet (p.1 * b)) s.1).2, ← hfs]
      _ = (DRCSemigroup.d (DRCSemigroup.r (p.1 * b) * s.1) *
            (DRCSemigroup.r (p.1 * b) * s.1)) * f.1 := by simp only [mul_assoc]
      _ = DRCSemigroup.r (p.1 * b) * f.1 := by rw [DRCSemigroup.d_mul, mul_assoc, ← hfs]
  calc lamMor p b s = e.1 * (e1.1 * b' * f1.1) * f.1 := by rw [hlam]; simp only [mul_assoc]
    _ = (e.1 * ((th (SmallAlgCat.domObj b) p).1 * b)) * (f1.1 * f.1) := by
        rw [hb'_eq, hb'_mul]; simp only [mul_assoc]
    _ = (e.1 * p.1) * b * (DRCSemigroup.r (p.1 * b) * f.1) := by rw [heb', hf1f, ← hep]
    _ = e.1 * (((p.1 * b) * DRCSemigroup.r (p.1 * b)) * f.1) := by simp only [mul_assoc]
    _ = (e.1 * p.1) * (b * f.1) := by rw [DRCSemigroup.mul_r]; simp only [mul_assoc]
    _ = e.1 * b * f.1 := by rw [← mul_assoc, ← hep]

/-- Explicit formula for `rhoMor` in `drcWeakChainedProjCat S` (`\eqref{eq:ebf}`):
$\rho(p, b, s) = e(p, b, s) \cdot b \cdot f(p, b, s)$. -/
theorem drc_rhoMor_eq (p : Proj S) (b : S) (s : Proj S) :
    @rhoMor S (drcWeakChainedProjCat S) p b s =
      (@projE S (drcWeakChainedProjCat S).toWeakProjCat p b s).1 * b *
        (@projFFinal S (drcWeakChainedProjCat S).toWeakProjCat p b s).1 := by
  let _ := drcWeakChainedProjCat S
  set e := projE p b s; set e2 := projE2 p b s; set f2 := projF2 p b s; set f := projFFinal p b s
  set b'' := leftRestrict e2
    (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))
    (leql_projE2_dom_rightRestrict p b s)
  have hrho : rhoMor p b s = (e.1 * e2.1) * b'' * (f2.1 * f.1) := by
    dsimp only [rhoMor]; rw [catOfDRC_comp, catOfDRC_comp]
    change (drcEval S (chainPair _) * b'') * drcEval S (chainPair _) = _
    rw [drcEval_chainPair, drcEval_chainPair]
  have hb''_eq : e2.1 * b'' * f2.1 = b'' := by
    have hd : DRCSemigroup.d b'' = e2.1 := by rw [← catOfDRC_dom b'']; exact leftRestrict_dom _
    have hr : DRCSemigroup.r b'' = f2.1 := by
      rw [← catOfDRC_ran b'']
      exact congrArg Subtype.val (projF2_eq_ranObj_leftRestrict_rightRestrict p b s).symm
    rw [← hd, DRCSemigroup.d_mul, ← hr, DRCSemigroup.mul_r]
  have hb''_mul : b'' = e2.1 * (b * (de (SmallAlgCat.ranObj b) s).1) := by
    dsimp only [b'']; rw [catOfDRC_leftRestrict, catOfDRC_rightRestrict]
  have hep : e.1 = e.1 * p.1 := drc_projE_mul_left p b s
  have hfs : f.1 = s.1 * f.1 := drc_s_mul_projFFinal p b s
  have hb''f : (b * (de (SmallAlgCat.ranObj b) s).1) * f.1 = b * f.1 := by
    rw [drcProjAlg_de, drcDelta_val, SmallAlgCat.ranObj_val, catOfDRC_ran]
    calc (b * DRCSemigroup.d (DRCSemigroup.r b * s.1)) * f.1
        = b * ((DRCSemigroup.d (DRCSemigroup.r b * s.1) * DRCSemigroup.r b) * (s.1 * f.1)) := by
          rw [← (d_proj_mul (r_mem_projSet b) s.1).2, ← hfs]; simp only [mul_assoc]
      _ = b * ((DRCSemigroup.d (DRCSemigroup.r b * s.1) * (DRCSemigroup.r b * s.1)) * f.1) := by
          simp only [mul_assoc]
      _ = (b * DRCSemigroup.r b) * (s.1 * f.1) := by rw [DRCSemigroup.d_mul]; simp only [mul_assoc]
      _ = b * f.1 := by rw [DRCSemigroup.mul_r, ← hfs]
  have hee2 : e.1 * e2.1 = e.1 * DRCSemigroup.d (b * s.1) := by
    have he2 : e2.1 = DRCSemigroup.r (p.1 * DRCSemigroup.d (b * s.1)) := by
      change (th (deMap b s) p).1 = _; rw [drcProjAlg_th, drcTheta_val, drcWeakProjCat_deMap_val]
    rw [he2]
    calc e.1 * DRCSemigroup.r (p.1 * DRCSemigroup.d (b * s.1))
        = (e.1 * p.1) *
            (DRCSemigroup.d (b * s.1) * DRCSemigroup.r (p.1 * DRCSemigroup.d (b * s.1))) := by
          rw [← hep, ← (r_mul_proj (d_mem_projSet (b * s.1)) p.1).1]
      _ = e.1 * ((p.1 * DRCSemigroup.d (b * s.1)) *
            DRCSemigroup.r (p.1 * DRCSemigroup.d (b * s.1))) := by simp only [mul_assoc]
      _ = (e.1 * p.1) * DRCSemigroup.d (b * s.1) := by
          rw [DRCSemigroup.mul_r]; exact (mul_assoc _ _ _).symm
      _ = e.1 * DRCSemigroup.d (b * s.1) := by rw [← hep]
  calc rhoMor p b s = e.1 * (e2.1 * b'' * f2.1) * f.1 := by rw [hrho]; simp only [mul_assoc]
    _ = (e.1 * e2.1) * ((b * (de (SmallAlgCat.ranObj b) s).1) * f.1) := by
        rw [hb''_eq, hb''_mul]; simp only [mul_assoc]
    _ = (e.1 * DRCSemigroup.d (b * s.1)) * (b * (s.1 * f.1)) := by rw [hee2, hb''f, ← hfs]
    _ = e.1 * ((DRCSemigroup.d (b * s.1) * (b * s.1)) * f.1) := by simp only [mul_assoc]
    _ = e.1 * b * (s.1 * f.1) := by rw [DRCSemigroup.d_mul]; simp only [mul_assoc]
    _ = e.1 * b * f.1 := by rw [← hfs]
end Formulas

/-- The chained projection category $\mathbf{C}(S) = (\mathbf{P}(S), \mathcal{C}(S),
\varepsilon(S))$ associated to a DRC-semigroup `S` (`thm:Cfunctor`). -/
@[instance_reducible]
noncomputable def drcChainedProjCat (S : Type u) [DRCSemigroup S] : ChainedProjCat S where
  toWeakChainedProjCat := drcWeakChainedProjCat S
  lam_eq_rho p b s := (drc_lamMor_eq p b s).trans (drc_rhoMor_eq p b s).symm

/-- Chained projection functor between `drcChainedProjCat S` and `drcChainedProjCat T` induced
by `f : DRCHom S T` (`thm:Cfunctor`). -/
noncomputable def bCHom {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) : @CPCHom S T (drcChainedProjCat S) (drcChainedProjCat T) := bWCPCHom f
@[simp, grind =] lemma bCHom_apply {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (a : S) : bCHom f a = f a := rfl

/-- The functor $\mathbf{C} : \mathbf{DRC} \to \mathbf{CPC}$ sending each DRC-semigroup `S` to
`drcChainedProjCat S` (`thm:Cfunctor`). -/
noncomputable def bCFunctor : DRCCat.{u} ⥤ CPCCat.{u} where
  obj S := @CPCCat.of S.carrier (drcChainedProjCat S.carrier)
  map {S T} f := @CPCCat.ofHom S.carrier T.carrier (drcChainedProjCat S.carrier)
    (drcChainedProjCat T.carrier) (bCHom f.hom)
  map_id _ := CPCCat.ext fun _ ↦ rfl; map_comp _ _ := CPCCat.ext fun _ ↦ rfl
lemma bCFunctor_obj_carrier (S : DRCCat.{u}) : (bCFunctor.obj S : Type u) = S := rfl
@[simp, grind =] lemma bCFunctor_map_apply {S T : DRCCat.{u}} (f : S ⟶ T) (a : S) :
    (bCFunctor.map f) a = f a := rfl
end DRCChainedProjCat

/-! ### 5. Concrete nontrivial witness on `drcChainedProjCat RectBandTwo` -/

namespace RectBandTwo
/-- In `drcChainedProjCat RectBandTwo`, the non-commuting projections `p = (0, 0)` and `s = (1, 1)`
and the morphism `b = (1, 0)` satisfy `dom b ≠ ran b`, `p * s ≠ s * p`, and
`lamMor p b s = rhoMor p b s ≠ b`. -/
theorem exists_nontrivial_cpc_rectBandTwo :
    let _ := drcChainedProjCat RectBandTwo
    ∃ (p s : Proj RectBandTwo) (b : RectBandTwo),
      SmallAlgCat.dom b ≠ SmallAlgCat.ran b ∧ p.1 * s.1 ≠ s.1 * p.1 ∧
        lamMor p b s = rhoMor p b s ∧ lamMor p b s ≠ b := by
  let _ := drcChainedProjCat RectBandTwo
  refine ⟨⟨⟨0, 0⟩, rfl⟩, ⟨⟨1, 1⟩, rfl⟩, ⟨1, 0⟩, ?_, by decide,
    ChainedProjCat.lam_eq_rho _ _ _, ?_⟩
  · simp only [catOfDRC_dom, catOfDRC_ran]; decide
  · rw [drc_lamMor_eq, projE_def, projFFinal_def, drcProjAlg_de, drcProjAlg_th,
      drcDelta_val, drcTheta_val, drcWeakProjCat_deMap_val, drcWeakProjCat_thMap_val]; decide
end RectBandTwo
end Papers.arxiv_2411_06633
