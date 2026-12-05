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

public import Mathlib.CategoryTheory.EqToHom
public import Papers.arxiv_2411_06633.ChainedProjectionCategory

/-!
# Correspondence between DRC-Semigroups and Chained Projection Categories

Formalization of Sections 6 and 7 (`\label{sect:CtoS}` and `\label{sect:iso}`) of `DRC.tex`:
the product `cpcMul` on a chained projection category, its domain/range formulas, associativity
via `lamMor` and `rhoMor`, its agreement with partial composition, chain evaluation, and
restrictions, the induced DRC-semigroup `drcOfCPC` and its projections, the functor
`bSFunctor : CPCCat ⥤ DRCCat`, the objectwise round-trip identities `drcChainedProjCat_drcOfCPC`
and `drcOfCPC_drcChainedProjCat`, the strict isomorphism of categories between `DRCCat` and
`CPCCat` (`bCFunctor_comp_bSFunctor`, `bSFunctor_comp_bCFunctor`, `drcEquivCPC`), and a concrete
non-Ehresmann witness on `RectBandTwo`.

## Main declarations

- **Product on a chained projection category**: `cpcMul`, `cpcMul_def`,
  `domObj_cpcMul`, `ranObj_cpcMul`, `dom_cpcMul`,
  `ran_cpcMul`, `cpcMul_cpcMul_eq_lamMor`,
  `cpcMul_cpcMul_right_eq_rhoMor`, `cpcMul_assoc`,
  `cpcMul_eq_comp`, `cpcMul_obj`, `cpcMul_leftRestrict`,
  `cpcMul_rightRestrict`.
- **DRC-semigroup construction and projections**: `drcOfCPC`, `drcOfCPC_mul`,
  `drcOfCPC_d`, `drcOfCPC_r`, `drcOfCPC_projSet`,
  `drcOfCPC_proj`, `drcOfCPC_d_cpcMul_obj`, `drcOfCPC_r_cpcMul_obj`,
  `drcProjAlg_drcOfCPC`.
- **Functor from `CPCCat` to `DRCCat`**: `bSHom`, `bSHom_apply`,
  `bSFunctor`, `bSFunctor_obj_carrier`, `bSFunctor_map_apply`.
- **Round-trip identities and category isomorphism**: `eval_chainMk_eq_foldl_cpcMul`,
  `catOfDRC_drcOfCPC`, `drcChainedProjCat_drcOfCPC`,
  `d_mul_r_mul_eq_mul`, `drcOfCPC_drcChainedProjCat`,
  `bCFunctor_comp_bSFunctor`, `bSFunctor_comp_bCFunctor`,
  `drcEquivCPC`, `instIsEquivalenceBCFunctor`,
  `instIsEquivalenceBSFunctor`, `bCFunctorFullyFaithful`,
  `bSFunctorFullyFaithful`.
- **Witness**: `RectBandTwo.exists_nontrivial_correspondence_rectBandTwo`.

## Source correspondence

- `DRC.tex`, Section 6 (`\label{sect:CtoS}`, lines 1881–2147):
  - Subsection 6.1 (`\label{subsect:S}`, lines 1888–2097): `\label{defn:pr}` (`cpcMul`,
    `cpcMul_def`), `\label{lem:draprb}` (`domObj_cpcMul`, `ranObj_cpcMul`, `dom_cpcMul`,
    `ran_cpcMul`), `\label{lem:abc}` (`cpcMul_cpcMul_eq_lamMor`,
    `cpcMul_cpcMul_right_eq_rhoMor`, `cpcMul_assoc`), `\label{lem:prcirc}`
    (`\label{prcirc1}`–`\label{prcirc3}`: `cpcMul_eq_comp`, `cpcMul_obj`, `cpcMul_leftRestrict`,
    `cpcMul_rightRestrict`), `\label{thm:S}` (`drcOfCPC`), `\label{prop:PSPCve}`
    (`\label{PSPCve1}`–`\label{PSPCve2}`: `drcOfCPC_projSet`, `drcOfCPC_d_cpcMul_obj`,
    `drcOfCPC_r_cpcMul_obj`, `drcProjAlg_drcOfCPC`).
  - Subsection 6.2 (`\label{subsect:Sfunctor}`, lines 2106–2147): `\label{thm:Sfunctor}` (`bSHom`,
    `bSFunctor`).
- `DRC.tex`, Section 7 (`\label{sect:iso}`, lines 2160–2269):
  - `\label{prop:CoS}` (`\label{CoS1}`–`\label{CoS3}`, lines 2188–2239): `drcProjAlg_drcOfCPC`,
    `catOfDRC_drcOfCPC`, `eval_chainMk_eq_foldl_cpcMul`, `drcChainedProjCat_drcOfCPC`.
  - `\label{prop:SoC}` and `\eqref{eq:DpqRpq}` (lines 2243–2269): `d_mul_r_mul_eq_mul`,
    `drcOfCPC_drcChainedProjCat`.
  - `\label{thm:iso}` (lines 2173–2183): `bCFunctor_comp_bSFunctor`, `bSFunctor_comp_bCFunctor`,
    `drcEquivCPC`, `instIsEquivalenceBCFunctor`, `instIsEquivalenceBSFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open ProjectionAlgebra (th de)

universe u v

/-! ### 1. Product on a chained projection category -/

section CPCProduct
variable {C : Type u} [ChainedProjCat C]

private lemma chainPair_congr {p₁ p₂ q₁ q₂ : SmallAlgCat.Obj C} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h₁ : projF p₁ q₁) (h₂ : projF p₂ q₂) : chainPair h₁ = chainPair h₂ := by
  subst hp hq; rfl

private lemma leftRestrict_congr {p₁ p₂ : SmallAlgCat.Obj C} {a₁ a₂ : C} (hp : p₁ = p₂)
    (ha : a₁ = a₂) (h₁ : LeftOrderedCat.leql p₁.1 (SmallAlgCat.dom a₁))
    (h₂ : LeftOrderedCat.leql p₂.1 (SmallAlgCat.dom a₂)) :
    leftRestrict p₁ a₁ h₁ = leftRestrict p₂ a₂ h₂ := by
  subst hp ha; rfl

private lemma rightRestrict_congr {a₁ a₂ : C} {q₁ q₂ : SmallAlgCat.Obj C} (ha : a₁ = a₂)
    (hq : q₁ = q₂) (h₁ : RightOrderedCat.leqr q₁.1 (SmallAlgCat.ran a₁))
    (h₂ : RightOrderedCat.leqr q₂.1 (SmallAlgCat.ran a₂)) :
    rightRestrict a₁ q₁ h₁ = rightRestrict a₂ q₂ h₂ := by
  subst ha hq; rfl

/-- The binary product $a \star b = a\downharpoonright_{p'} \circ \varepsilon[p', q'] \circ
{}_{q'}\downharpoonleft b$ on a chained projection category `C`, where $p = \mathbf{r}(a)$,
$q = \mathbf{d}(b)$, $p' = q\delta_p$, and $q' = p\theta_q$ (`defn:pr`). -/
noncomputable def cpcMul (a b : C) : C :=
  let p := SmallAlgCat.ranObj a
  let q := SmallAlgCat.domObj b
  let a' := rightRestrict a (de p q) (leqr_de_ranObj a q)
  let mid := WeakChainedProjCat.eval (chainPair (projF_de_th p q))
  let b' := leftRestrict (th q p) b (leql_th_domObj p b)
  let step1 := SmallAlgCat.comp a' mid ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm)
  SmallAlgCat.comp step1 b'
    ((SmallAlgCat.ran_comp _).trans ((ran_eval_chainPair _ _).trans (leftRestrict_dom _).symm))

/-- Definitional unfolding of `cpcMul`. -/
lemma cpcMul_def (a b : C) :
    cpcMul a b =
      SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict a (de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b))
            (leqr_de_ranObj a (SmallAlgCat.domObj b)))
          (WeakChainedProjCat.eval
            (chainPair (projF_de_th (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b))))
          ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm))
        (leftRestrict (th (SmallAlgCat.domObj b) (SmallAlgCat.ranObj a)) b
          (leql_th_domObj (SmallAlgCat.ranObj a) b))
        ((SmallAlgCat.ran_comp _).trans
          ((ran_eval_chainPair _ _).trans (leftRestrict_dom _).symm)) := rfl

/-- Domain object of `cpcMul a b` (`lem:draprb`): $\mathbf{d}(a \star b) = \mathbf{d}(b)\Delta_a$.
-/
@[simp, grind =] theorem domObj_cpcMul (a b : C) :
    SmallAlgCat.domObj (cpcMul a b) = deMap a (SmallAlgCat.domObj b) := by
  rw [cpcMul_def, SmallAlgCat.domObj_comp, SmallAlgCat.domObj_comp,
    domObj_rightRestrict_de_ranObj]

/-- Range object of `cpcMul a b` (`lem:draprb`): $\mathbf{r}(a \star b) = \mathbf{r}(a)\Theta_b$.
-/
@[simp, grind =] theorem ranObj_cpcMul (a b : C) :
    SmallAlgCat.ranObj (cpcMul a b) = thMap b (SmallAlgCat.ranObj a) := by
  rw [cpcMul_def, SmallAlgCat.ranObj_comp, ranObj_leftRestrict_th_domObj]

/-- Domain identity of `cpcMul a b` (`lem:draprb`). -/
@[simp, grind =] theorem dom_cpcMul (a b : C) :
    SmallAlgCat.dom (cpcMul a b) = (deMap a (SmallAlgCat.domObj b)).1 :=
  congrArg Subtype.val (domObj_cpcMul a b)

/-- Range identity of `cpcMul a b` (`lem:draprb`). -/
@[simp, grind =] theorem ran_cpcMul (a b : C) :
    SmallAlgCat.ran (cpcMul a b) = (thMap b (SmallAlgCat.ranObj a)).1 :=
  congrArg Subtype.val (ranObj_cpcMul a b)

/-- Right-order bound $e(p, b, s) \le_r \mathbf{r}(a)$ for $p = \mathbf{r}(a)$. -/
lemma leqr_projE_ran (a b : C) (s : SmallAlgCat.Obj C) :
    RightOrderedCat.leqr (projE (SmallAlgCat.ranObj a) b s).1 (SmallAlgCat.ran a) :=
  obj_le_iff_leqr.mp (projE_le (SmallAlgCat.ranObj a) b s)

/-- Left-order bound $f(p, b, s) \le_l \mathbf{d}(c)$ for $s = \mathbf{d}(c)$. -/
lemma leql_projFFinal_dom (p : SmallAlgCat.Obj C) (b c : C) :
    LeftOrderedCat.leql (projFFinal p b (SmallAlgCat.domObj c)).1 (SmallAlgCat.dom c) :=
  obj_le_iff_leql.mp (projFFinal_le p b (SmallAlgCat.domObj c))

/-- Left-associated triple product factorization via `lamMor` (first half of `lem:abc`):
$(a \star b) \star c = a\downharpoonright_e \circ \lambda(p, b, s) \circ {}_f\downharpoonleft c$. -/
theorem cpcMul_cpcMul_eq_lamMor (a b c : C) :
    let p := SmallAlgCat.ranObj a
    let s := SmallAlgCat.domObj c
    cpcMul (cpcMul a b) c =
      SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict a (projE p b s) (leqr_projE_ran a b s))
          (lamMor p b s) ((rightRestrict_ran _).trans (dom_lamMor p b s).symm))
        (leftRestrict (projFFinal p b s) c (leql_projFFinal_dom p b c))
        ((SmallAlgCat.ran_comp _).trans
          ((ran_lamMor p b s).trans (leftRestrict_dom _).symm)) := by
  set p := SmallAlgCat.ranObj a; set q := SmallAlgCat.domObj b; set s := SmallAlgCat.domObj c
  set p' := de p q; set q' := th q p
  set a' := rightRestrict a p' (leqr_de_ranObj a q)
  set g := WeakChainedProjCat.eval (chainPair (projF_de_th p q))
  set b' := leftRestrict q' b (leql_th_domObj p b)
  set ag := SmallAlgCat.comp a' g ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm)
  set t := SmallAlgCat.ranObj (cpcMul a b)
  have ht : t = thMap b p := ranObj_cpcMul a b
  have ht' : de t s = projF1 p b s := by rw [ht, projF1_def]
  have hs' : th s t = projFFinal p b s := by rw [ht, projFFinal_def]
  have hab : cpcMul a b = SmallAlgCat.comp ag b'
      ((SmallAlgCat.ran_comp _).trans ((ran_eval_chainPair _ _).trans (leftRestrict_dom _).symm)) :=
    rfl
  have hrb' : RightOrderedCat.leqr (de t s).1 (SmallAlgCat.ran b') := by
    change RightOrderedCat.leqr (de t s).1 (SmallAlgCat.ranObj b').1
    rw [ht', ranObj_leftRestrict_th_domObj]; exact obj_le_iff_leqr.mp (projF1_le_thMap p b s)
  set b'Res := rightRestrict b' (de t s) hrb'
  have hb'Res : b'Res = rightRestrict b' (projF1 p b s) (leqr_projF1_ran_leftRestrict p b s) :=
    rightRestrict_congr rfl ht' hrb' (leqr_projF1_ran_leftRestrict p b s)
  have hv : SmallAlgCat.domObj b'Res = projE1 p b s := by
    rw [hb'Res]; exact (projE1_eq_domObj_rightRestrict_leftRestrict p b s).symm
  have hvg : RightOrderedCat.leqr (SmallAlgCat.domObj b'Res).1 (SmallAlgCat.ran g) := by
    rw [hv, ran_eval_chainPair]
    exact obj_le_iff_leqr.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE q' (deMap b s)))
  have hvag : RightOrderedCat.leqr (SmallAlgCat.domObj b'Res).1 (SmallAlgCat.ran ag) := by
    rw [SmallAlgCat.ran_comp]; exact hvg
  set gRes := rightRestrict g (SmallAlgCat.domObj b'Res) hvg
  have hu_eq : de p' (SmallAlgCat.domObj b'Res) = projE p b s := by
    rw [hv, projE1_def]
    calc de (de p q) (de (th q p) (deMap b s))
        = (de (de p q) ∘ de (th q p)) (deMap b s) := rfl
      _ = (de p ∘ de q) (deMap b s) := by rw [← de_comp_eq_de_de_th p q]
      _ = de p (deMap b s) := by rw [Function.comp_apply, de_domObj_deMap b s]
  have hgRes : gRes = WeakChainedProjCat.eval (chainPair (projF_projE_projE1 p b s)) := by
    dsimp only [gRes, g]
    rw [rightRestrict_evalPair]
    exact congrArg WeakChainedProjCat.eval (chainPair_congr hu_eq hv _ _)
  have hu : SmallAlgCat.domObj gRes = projE p b s := by rw [hgRes, domObj_eval_chainPair]
  have hua' : RightOrderedCat.leqr (SmallAlgCat.domObj gRes).1 (SmallAlgCat.ran a') := by
    rw [hu, rightRestrict_ran]
    have hle : projE p b s ≤ de p q := by
      rw [← hu_eq]; exact (WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE p' _)
    exact obj_le_iff_leqr.mp hle
  have ha'Res : rightRestrict a' (SmallAlgCat.domObj gRes) hua' =
      rightRestrict a (projE p b s) (leqr_projE_ran a b s) := by
    have h1 : rightRestrict a' (SmallAlgCat.domObj gRes) hua' =
        rightRestrict a (SmallAlgCat.domObj gRes) (hu ▸ leqr_projE_ran a b s) :=
      rightRestrict_rightRestrict (leqr_de_ranObj a q) hua' _
    exact h1.trans (rightRestrict_congr rfl hu _ _)
  have hmid2 : WeakChainedProjCat.eval (chainPair (projF_de_th t s)) =
      WeakChainedProjCat.eval (chainPair (projF_projF1_projFFinal p b s)) :=
    congrArg WeakChainedProjCat.eval (chainPair_congr ht' hs' _ _)
  have hcRes : leftRestrict (th s t) c (leql_th_domObj t c) =
      leftRestrict (projFFinal p b s) c (leql_projFFinal_dom p b c) :=
    leftRestrict_congr hs' rfl _ _
  have hrr1 : rightRestrict (cpcMul a b) (de t s) (leqr_de_ranObj (cpcMul a b) s) =
      SmallAlgCat.comp (rightRestrict ag (SmallAlgCat.domObj b'Res) hvag) b'Res
        (by rw [rightRestrict_ran hvag]; rfl) :=
    rightRestrict_comp hrb' _ hvag (leqr_de_ranObj (cpcMul a b) s)
  have hrr2 : rightRestrict ag (SmallAlgCat.domObj b'Res) hvag =
      SmallAlgCat.comp (rightRestrict a' (SmallAlgCat.domObj gRes) hua') gRes
        (by rw [rightRestrict_ran hua']; rfl) :=
    rightRestrict_comp hvg _ hua' hvag
  rw [cpcMul_def (cpcMul a b) c]
  have ha'g_ran :
      SmallAlgCat.ran (SmallAlgCat.comp (rightRestrict a' (SmallAlgCat.domObj gRes) hua')
        gRes ((rightRestrict_ran hua').trans (SmallAlgCat.domObj_val gRes))) =
      SmallAlgCat.dom b'Res :=
    (SmallAlgCat.ran_comp _).trans ((rightRestrict_ran hvg).trans (SmallAlgCat.domObj_val b'Res))
  have ha'gb'_ran : SmallAlgCat.ran
      (SmallAlgCat.comp (SmallAlgCat.comp (rightRestrict a' (SmallAlgCat.domObj gRes) hua')
        gRes ((rightRestrict_ran hua').trans (SmallAlgCat.domObj_val gRes))) b'Res ha'g_ran) =
      SmallAlgCat.dom (WeakChainedProjCat.eval (chainPair (projF_de_th t s))) :=
    (SmallAlgCat.ran_comp ha'g_ran).trans ((rightRestrict_ran hrb').trans
      (dom_eval_chainPair _ _).symm)
  have hL1 : SmallAlgCat.comp (rightRestrict (cpcMul a b) (de t s) (leqr_de_ranObj (cpcMul a b) s))
      (WeakChainedProjCat.eval (chainPair (projF_de_th t s)))
      ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm) =
      SmallAlgCat.comp (rightRestrict a (projE p b s) (leqr_projE_ran a b s)) (lamMor p b s)
        ((rightRestrict_ran _).trans (dom_lamMor p b s).symm) := by
    have hstep1 : SmallAlgCat.comp
        (rightRestrict (cpcMul a b) (de t s) (leqr_de_ranObj (cpcMul a b) s))
        (WeakChainedProjCat.eval (chainPair (projF_de_th t s)))
        ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm) =
        SmallAlgCat.comp
          (SmallAlgCat.comp (SmallAlgCat.comp (rightRestrict a' (SmallAlgCat.domObj gRes) hua')
            gRes ((rightRestrict_ran hua').trans (SmallAlgCat.domObj_val gRes))) b'Res ha'g_ran)
          (WeakChainedProjCat.eval (chainPair (projF_de_th t s))) ha'gb'_ran :=
      SmallAlgCat.comp_congr (hrr1.trans (SmallAlgCat.comp_congr hrr2 rfl _ ha'g_ran)) rfl _
        ha'gb'_ran
    have hstep2 : SmallAlgCat.comp
        (SmallAlgCat.comp (SmallAlgCat.comp (rightRestrict a' (SmallAlgCat.domObj gRes) hua')
          gRes ((rightRestrict_ran hua').trans (SmallAlgCat.domObj_val gRes))) b'Res ha'g_ran)
        (WeakChainedProjCat.eval (chainPair (projF_de_th t s))) ha'gb'_ran =
        SmallAlgCat.comp (rightRestrict a' (SmallAlgCat.domObj gRes) hua')
          (SmallAlgCat.comp (SmallAlgCat.comp gRes b'Res
              ((rightRestrict_ran hvg).trans (SmallAlgCat.domObj_val b'Res)))
            (WeakChainedProjCat.eval (chainPair (projF_de_th t s)))
            ((SmallAlgCat.ran_comp _).trans
              ((rightRestrict_ran hrb').trans (dom_eval_chainPair _ _).symm)))
          ((rightRestrict_ran hua').trans ((SmallAlgCat.dom_comp _).trans
            ((SmallAlgCat.dom_comp _).trans (SmallAlgCat.domObj_val gRes).symm)).symm) :=
      (SmallAlgCat.comp_congr
        (SmallAlgCat.comp_assoc'
          ((rightRestrict_ran hua').trans (SmallAlgCat.domObj_val gRes))
          ((rightRestrict_ran hvg).trans (SmallAlgCat.domObj_val b'Res))
          ha'g_ran
          ((rightRestrict_ran hua').trans ((SmallAlgCat.dom_comp _).trans
            (SmallAlgCat.domObj_val gRes).symm).symm))
        rfl ha'gb'_ran
        ((SmallAlgCat.ran_comp _).trans ((SmallAlgCat.ran_comp _).trans
          ((rightRestrict_ran hrb').trans (dom_eval_chainPair _ _).symm)))).trans
        (SmallAlgCat.comp_assoc' _ _ _ _)
    refine (hstep1.trans hstep2).trans (SmallAlgCat.comp_congr ha'Res ?_ _ _)
    exact SmallAlgCat.comp_congr (SmallAlgCat.comp_congr hgRes hb'Res _ _) hmid2 _ _
  exact SmallAlgCat.comp_congr hL1 hcRes _ _

/-- Right-associated triple product factorization via `rhoMor` (second half of `lem:abc`):
$a \star (b \star c) = a\downharpoonright_e \circ \rho(p, b, s) \circ {}_f\downharpoonleft c$. -/
theorem cpcMul_cpcMul_right_eq_rhoMor (a b c : C) :
    let p := SmallAlgCat.ranObj a
    let s := SmallAlgCat.domObj c
    cpcMul a (cpcMul b c) =
      SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict a (projE p b s) (leqr_projE_ran a b s))
          (rhoMor p b s) ((rightRestrict_ran _).trans (dom_rhoMor p b s).symm))
        (leftRestrict (projFFinal p b s) c (leql_projFFinal_dom p b c))
        ((SmallAlgCat.ran_comp _).trans
          ((ran_rhoMor p b s).trans (leftRestrict_dom _).symm)) := by
  set p := SmallAlgCat.ranObj a; set r := SmallAlgCat.ranObj b; set s := SmallAlgCat.domObj c
  set r' := de r s; set s' := th s r
  set b'' := rightRestrict b r' (leqr_de_ranObj b s)
  set h := WeakChainedProjCat.eval (chainPair (projF_de_th r s))
  set c' := leftRestrict s' c (leql_th_domObj r c)
  set bh := SmallAlgCat.comp b'' h ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm)
  set w := SmallAlgCat.domObj (cpcMul b c)
  have hw : w = deMap b s := domObj_cpcMul b c
  have hp' : de p w = projE p b s := by rw [hw, projE_def]
  have hw' : th w p = projE2 p b s := by rw [hw, projE2_def]
  have hlb'' : LeftOrderedCat.leql (th w p).1 (SmallAlgCat.dom b'') := by
    change LeftOrderedCat.leql (th w p).1 (SmallAlgCat.domObj b'').1
    rw [hw', domObj_rightRestrict_de_ranObj]; exact obj_le_iff_leql.mp (projE2_le_deMap p b s)
  have hlbh : LeftOrderedCat.leql (th w p).1 (SmallAlgCat.dom bh) := by
    rw [SmallAlgCat.dom_comp]; exact hlb''
  set b''Res := leftRestrict (th w p) b'' hlb''
  have hb''Res : b''Res =
      leftRestrict (projE2 p b s) b'' (leql_projE2_dom_rightRestrict p b s) :=
    leftRestrict_congr hw' rfl hlb'' (leql_projE2_dom_rightRestrict p b s)
  have hy : SmallAlgCat.ranObj b''Res = projF2 p b s := by
    rw [hb''Res]; exact (projF2_eq_ranObj_leftRestrict_rightRestrict p b s).symm
  have hyh : LeftOrderedCat.leql (SmallAlgCat.ranObj b''Res).1 (SmallAlgCat.dom h) := by
    rw [hy, dom_eval_chainPair]
    exact obj_le_iff_leql.mp ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE r' (thMap b p)))
  set hRes := leftRestrict (SmallAlgCat.ranObj b''Res) h hyh
  have hz_eq : th s' (SmallAlgCat.ranObj b''Res) = projFFinal p b s := by
    rw [hy, projF2_def]
    calc th (th s r) (th (de r s) (thMap b p))
        = (th (th s r) ∘ th (de r s)) (thMap b p) := rfl
      _ = (th s ∘ th r) (thMap b p) := by rw [← th_comp_eq_th_de_th r s]
      _ = th s (thMap b p) := by rw [Function.comp_apply, th_ranObj_thMap b p]
  have hhRes : hRes = WeakChainedProjCat.eval (chainPair (projF_projF2_projFFinal p b s)) := by
    dsimp only [hRes, h]
    rw [leftRestrict_evalPair]
    exact congrArg WeakChainedProjCat.eval (chainPair_congr hy hz_eq _ _)
  have hbhRes : leftRestrict (th w p) bh hlbh =
      SmallAlgCat.comp b''Res hRes (by rw [leftRestrict_dom hyh]; rfl) :=
    leftRestrict_comp hlb'' _ hyh hlbh
  have hz : SmallAlgCat.ranObj (leftRestrict (th w p) bh hlbh) = projFFinal p b s := by
    rw [hbhRes, SmallAlgCat.ranObj_comp, hhRes, ranObj_eval_chainPair]
  have hzc' : LeftOrderedCat.leql (SmallAlgCat.ranObj (leftRestrict (th w p) bh hlbh)).1
      (SmallAlgCat.dom c') := by
    rw [hz, leftRestrict_dom]
    have hle : projFFinal p b s ≤ th s r := by
      rw [← hz_eq]; exact (WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE s' _)
    exact obj_le_iff_leql.mp hle
  have hc'Res : leftRestrict (SmallAlgCat.ranObj (leftRestrict (th w p) bh hlbh)) c' hzc' =
      leftRestrict (projFFinal p b s) c (leql_projFFinal_dom p b c) := by
    have h1 := leftRestrict_leftRestrict (leql_th_domObj r c) hzc' (hz ▸ leql_projFFinal_dom p b c)
    exact h1.trans (leftRestrict_congr hz rfl _ _)
  have haRes : rightRestrict a (de p w) (leqr_de_ranObj a w) =
      rightRestrict a (projE p b s) (leqr_projE_ran a b s) :=
    rightRestrict_congr rfl hp' _ _
  have hmid1 : WeakChainedProjCat.eval (chainPair (projF_de_th p w)) =
      WeakChainedProjCat.eval (chainPair (projF_projE_projE2 p b s)) :=
    congrArg WeakChainedProjCat.eval (chainPair_congr hp' hw' _ _)
  have hlr1 : leftRestrict (th w p) (cpcMul b c) (leql_th_domObj p (cpcMul b c)) =
      SmallAlgCat.comp (leftRestrict (th w p) bh hlbh)
        (leftRestrict (SmallAlgCat.ranObj (leftRestrict (th w p) bh hlbh)) c' hzc')
        (by rw [leftRestrict_dom hzc']; rfl) :=
    leftRestrict_comp hlbh _ hzc' (leql_th_domObj p (cpcMul b c))
  have hbh_ran : SmallAlgCat.ran (SmallAlgCat.comp b''Res hRes
      ((SmallAlgCat.ranObj_val b''Res).symm.trans (leftRestrict_dom hyh).symm)) =
      SmallAlgCat.dom (leftRestrict (SmallAlgCat.ranObj (leftRestrict (th w p) bh hlbh)) c' hzc') :=
    (congrArg SmallAlgCat.ran hbhRes).symm.trans (leftRestrict_dom hzc').symm
  have ha_mid_ran :
      SmallAlgCat.ran (SmallAlgCat.comp (rightRestrict a (de p w) (leqr_de_ranObj a w))
        (WeakChainedProjCat.eval (chainPair (projF_de_th p w)))
        ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm)) =
      SmallAlgCat.dom (SmallAlgCat.comp b''Res hRes
        ((SmallAlgCat.ranObj_val b''Res).symm.trans (leftRestrict_dom hyh).symm)) :=
    (SmallAlgCat.ran_comp _).trans ((ran_eval_chainPair _ _).trans
      ((SmallAlgCat.dom_comp _).trans (leftRestrict_dom hlb'')).symm)
  rw [cpcMul_def a (cpcMul b c)]
  have hL1 : SmallAlgCat.comp
      (SmallAlgCat.comp (rightRestrict a (de p w) (leqr_de_ranObj a w))
        (WeakChainedProjCat.eval (chainPair (projF_de_th p w)))
        ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm))
      (leftRestrict (th w p) (cpcMul b c) (leql_th_domObj p (cpcMul b c)))
      ((SmallAlgCat.ran_comp _).trans ((ran_eval_chainPair _ _).trans (leftRestrict_dom _).symm)) =
      SmallAlgCat.comp
        (SmallAlgCat.comp
          (SmallAlgCat.comp (rightRestrict a (de p w) (leqr_de_ranObj a w))
            (WeakChainedProjCat.eval (chainPair (projF_de_th p w)))
            ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm))
          (SmallAlgCat.comp b''Res hRes
            ((SmallAlgCat.ranObj_val b''Res).symm.trans (leftRestrict_dom hyh).symm)) ha_mid_ran)
        (leftRestrict (SmallAlgCat.ranObj (leftRestrict (th w p) bh hlbh)) c' hzc')
        ((SmallAlgCat.ran_comp ha_mid_ran).trans hbh_ran) :=
    (SmallAlgCat.comp_congr rfl (hlr1.trans (SmallAlgCat.comp_congr hbhRes rfl _ hbh_ran)) _
      (ha_mid_ran.trans (SmallAlgCat.dom_comp hbh_ran).symm)).trans
      (SmallAlgCat.comp_assoc' ha_mid_ran hbh_ran _ _).symm
  have hL2 : SmallAlgCat.comp
      (SmallAlgCat.comp (rightRestrict a (de p w) (leqr_de_ranObj a w))
        (WeakChainedProjCat.eval (chainPair (projF_de_th p w)))
        ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm))
      (SmallAlgCat.comp b''Res hRes
        ((SmallAlgCat.ranObj_val b''Res).symm.trans (leftRestrict_dom hyh).symm)) ha_mid_ran =
      SmallAlgCat.comp (rightRestrict a (projE p b s) (leqr_projE_ran a b s)) (rhoMor p b s)
        ((rightRestrict_ran _).trans (dom_rhoMor p b s).symm) := by
    have h1 := SmallAlgCat.comp_assoc'
      ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm)
      ((ran_eval_chainPair _ _).trans
        ((SmallAlgCat.dom_comp _).trans (leftRestrict_dom hlb'')).symm)
      ha_mid_ran
      ((rightRestrict_ran _).trans ((SmallAlgCat.dom_comp _).trans (dom_eval_chainPair _ _)).symm)
    have h2 : SmallAlgCat.comp (WeakChainedProjCat.eval (chainPair (projF_de_th p w)))
        (SmallAlgCat.comp b''Res hRes
          ((SmallAlgCat.ranObj_val b''Res).symm.trans (leftRestrict_dom hyh).symm))
        ((ran_eval_chainPair _ _).trans
          ((SmallAlgCat.dom_comp _).trans (leftRestrict_dom hlb'')).symm) = rhoMor p b s := by
      refine (SmallAlgCat.comp_assoc'
        ((ran_eval_chainPair _ _).trans (leftRestrict_dom hlb'').symm)
        ((SmallAlgCat.ranObj_val b''Res).symm.trans (leftRestrict_dom hyh).symm)
        ((SmallAlgCat.ran_comp _).trans ((SmallAlgCat.ranObj_val b''Res).symm.trans
          (leftRestrict_dom hyh).symm))
        _).symm.trans ?_
      exact SmallAlgCat.comp_congr (SmallAlgCat.comp_congr hmid1 hb''Res _ _) hhRes _ _
    exact h1.trans (SmallAlgCat.comp_congr haRes h2 _ _)
  exact hL1.trans (SmallAlgCat.comp_congr hL2 hc'Res _ _)

/-- Associativity of `cpcMul` (`lem:abc`): $(a \star b) \star c = a \star (b \star c)$. -/
theorem cpcMul_assoc (a b c : C) : cpcMul (cpcMul a b) c = cpcMul a (cpcMul b c) := by
  rw [cpcMul_cpcMul_eq_lamMor, cpcMul_cpcMul_right_eq_rhoMor]
  exact SmallAlgCat.comp_congr
    (SmallAlgCat.comp_congr rfl
      (ChainedProjCat.lam_eq_rho (SmallAlgCat.ranObj a) b (SmallAlgCat.domObj c)) _ _)
    rfl _ _

/-- Part (i) of `lem:prcirc`: if $\mathbf{r}(a) = \mathbf{d}(b)$, then $a \star b = a \circ b$. -/
theorem cpcMul_eq_comp {a b : C} (h : SmallAlgCat.ran a = SmallAlgCat.dom b) :
    cpcMul a b = SmallAlgCat.comp a b h := by
  have hpq : SmallAlgCat.ranObj a = SmallAlgCat.domObj b := SmallAlgCat.Obj.ext h
  have hp' : de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b) = SmallAlgCat.ranObj a := by
    rw [hpq, ProjectionAlgebra.de_self]
  have hq' : th (SmallAlgCat.domObj b) (SmallAlgCat.ranObj a) = SmallAlgCat.domObj b := by
    rw [hpq, ProjectionAlgebra.th_self]
  have ha' : rightRestrict a (de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b))
      (leqr_de_ranObj a (SmallAlgCat.domObj b)) = a := by
    have hrefl : RightOrderedCat.leqr (SmallAlgCat.ranObj a).1 (SmallAlgCat.ran a) :=
      RightOrderedCat.leqr_refl (SmallAlgCat.ran a)
    exact (rightRestrict_congr rfl hp' _ hrefl).trans (rightRestrict_self a hrefl)
  have hmid : WeakChainedProjCat.eval
      (chainPair (projF_de_th (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b))) =
      (SmallAlgCat.ranObj a).1 := by
    rw [chainPair_congr hp' (hq'.trans hpq.symm) _ (projF_refl _), eval_chainPair_self]
  have hb' : leftRestrict (th (SmallAlgCat.domObj b) (SmallAlgCat.ranObj a)) b
      (leql_th_domObj (SmallAlgCat.ranObj a) b) = b := by
    have hrefl : LeftOrderedCat.leql (SmallAlgCat.domObj b).1 (SmallAlgCat.dom b) :=
      LeftOrderedCat.leql_refl (SmallAlgCat.dom b)
    exact (leftRestrict_congr hq' rfl _ hrefl).trans (leftRestrict_self b hrefl)
  rw [cpcMul_def]
  calc SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict a _ _) (WeakChainedProjCat.eval _) _)
        (leftRestrict _ b _) _
      = SmallAlgCat.comp (SmallAlgCat.comp a (SmallAlgCat.ranObj a).1
          (by rw [SmallAlgCat.ranObj_val, SmallAlgCat.dom_ran])) b
          (by rw [SmallAlgCat.ran_comp, SmallAlgCat.ranObj_val, SmallAlgCat.ran_ran]; exact h) :=
        SmallAlgCat.comp_congr (SmallAlgCat.comp_congr ha' hmid _ _) hb' _ _
    _ = SmallAlgCat.comp a b h :=
        SmallAlgCat.comp_congr (SmallAlgCat.comp_obj_right _) rfl _ _

/-- Part (ii) of `lem:prcirc`: for objects $p, q$, $p \star q = \varepsilon[q\delta_p, p\theta_q]$.
-/
@[simp, grind =] theorem cpcMul_obj (p q : SmallAlgCat.Obj C) :
    cpcMul p.1 q.1 = WeakChainedProjCat.eval (chainPair (projF_de_th p q)) := by
  have hp : SmallAlgCat.ranObj p.1 = p := SmallAlgCat.ranObj_coe_obj p
  have hq : SmallAlgCat.domObj q.1 = q := SmallAlgCat.domObj_coe_obj q
  have ha' : rightRestrict p.1 (de (SmallAlgCat.ranObj p.1) (SmallAlgCat.domObj q.1))
      (leqr_de_ranObj p.1 (SmallAlgCat.domObj q.1)) = (de p q).1 := by
    rw [rightRestrict_obj]; exact congrArg Subtype.val (by rw [hp, hq])
  have hmid : WeakChainedProjCat.eval
      (chainPair (projF_de_th (SmallAlgCat.ranObj p.1) (SmallAlgCat.domObj q.1))) =
      WeakChainedProjCat.eval (chainPair (projF_de_th p q)) :=
    congrArg WeakChainedProjCat.eval (chainPair_congr (by rw [hp, hq]) (by rw [hp, hq]) _ _)
  have hb' : leftRestrict (th (SmallAlgCat.domObj q.1) (SmallAlgCat.ranObj p.1)) q.1
      (leql_th_domObj (SmallAlgCat.ranObj p.1) q.1) = (th q p).1 := by
    rw [leftRestrict_obj]; exact congrArg Subtype.val (by rw [hp, hq])
  rw [cpcMul_def]
  calc SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict p.1 _ _) (WeakChainedProjCat.eval _) _)
        (leftRestrict _ q.1 _) _
      = SmallAlgCat.comp
          (SmallAlgCat.comp (de p q).1
            (WeakChainedProjCat.eval (chainPair (projF_de_th p q)))
            (by rw [SmallAlgCat.Obj.ran_eq, dom_eval_chainPair]))
          (th q p).1
          (by rw [SmallAlgCat.ran_comp, ran_eval_chainPair, SmallAlgCat.Obj.dom_eq]) :=
        SmallAlgCat.comp_congr (SmallAlgCat.comp_congr ha' hmid _ _) hb' _ _
    _ = WeakChainedProjCat.eval (chainPair (projF_de_th p q)) := by
        rw [SmallAlgCat.comp_obj_right, SmallAlgCat.obj_comp_left]

/-- Part (iii) of `lem:prcirc` (left): for $p \le \mathbf{d}(a)$,
$p \star a = {}_p\downharpoonleft a$. -/
theorem cpcMul_leftRestrict {p : SmallAlgCat.Obj C} {a : C} (hp : p ≤ SmallAlgCat.domObj a) :
    cpcMul p.1 a = leftRestrict p a (obj_le_iff_leql.mp hp) := by
  have hpa : paLE p (SmallAlgCat.domObj a) := (WeakProjCat.obj_le_iff_paLE _ _).mp hp
  have hrp : SmallAlgCat.ranObj p.1 = p := SmallAlgCat.ranObj_coe_obj p
  have hp' : de (SmallAlgCat.ranObj p.1) (SmallAlgCat.domObj a) = p := by
    rw [hrp]; exact (paLE_eq_de_symm hpa).symm
  have hs' : th (SmallAlgCat.domObj a) (SmallAlgCat.ranObj p.1) = p := by
    rw [hrp]; exact (paLE_eq_th hpa).symm
  have ha' : rightRestrict p.1 (de (SmallAlgCat.ranObj p.1) (SmallAlgCat.domObj a))
      (leqr_de_ranObj p.1 (SmallAlgCat.domObj a)) = p.1 := by
    rw [rightRestrict_obj]; exact congrArg Subtype.val hp'
  have hmid : WeakChainedProjCat.eval
      (chainPair (projF_de_th (SmallAlgCat.ranObj p.1) (SmallAlgCat.domObj a))) = p.1 := by
    rw [chainPair_congr hp' hs' _ (projF_refl p), eval_chainPair_self]
  have hpa_leql : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a) := obj_le_iff_leql.mp hp
  have hb' : leftRestrict (th (SmallAlgCat.domObj a) (SmallAlgCat.ranObj p.1)) a
      (leql_th_domObj (SmallAlgCat.ranObj p.1) a) = leftRestrict p a hpa_leql :=
    leftRestrict_congr hs' rfl _ _
  rw [cpcMul_def]
  calc SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict p.1 _ _) (WeakChainedProjCat.eval _) _)
        (leftRestrict _ a _) _
      = SmallAlgCat.comp
          (SmallAlgCat.comp p.1 p.1 (by rw [SmallAlgCat.Obj.ran_eq, SmallAlgCat.Obj.dom_eq]))
          (leftRestrict p a hpa_leql)
          (by rw [SmallAlgCat.ran_comp, SmallAlgCat.Obj.ran_eq, leftRestrict_dom hpa_leql]) :=
        SmallAlgCat.comp_congr (SmallAlgCat.comp_congr ha' hmid _ _) hb' _ _
    _ = leftRestrict p a hpa_leql :=
        (SmallAlgCat.comp_congr (SmallAlgCat.obj_comp_left _) rfl _
          ((SmallAlgCat.Obj.ran_eq p).trans (leftRestrict_dom hpa_leql).symm)).trans
          (SmallAlgCat.obj_comp_left _)

/-- Part (iii) of `lem:prcirc` (right): for $q \le \mathbf{r}(a)$,
$a \star q = a\downharpoonright_q$. -/
theorem cpcMul_rightRestrict {a : C} {q : SmallAlgCat.Obj C} (hq : q ≤ SmallAlgCat.ranObj a) :
    cpcMul a q.1 = rightRestrict a q (obj_le_iff_leqr.mp hq) := by
  have hqa : paLE q (SmallAlgCat.ranObj a) := (WeakProjCat.obj_le_iff_paLE _ _).mp hq
  have hdq : SmallAlgCat.domObj q.1 = q := SmallAlgCat.domObj_coe_obj q
  have hs' : de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj q.1) = q := by
    rw [hdq]; exact (paLE_eq_de hqa).symm
  have hq' : th (SmallAlgCat.domObj q.1) (SmallAlgCat.ranObj a) = q := by
    rw [hdq]; exact (paLE_eq_th_symm hqa).symm
  have hqa_leqr : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a) := obj_le_iff_leqr.mp hq
  have ha' : rightRestrict a (de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj q.1))
      (leqr_de_ranObj a (SmallAlgCat.domObj q.1)) = rightRestrict a q hqa_leqr :=
    rightRestrict_congr rfl hs' _ _
  have hmid : WeakChainedProjCat.eval
      (chainPair (projF_de_th (SmallAlgCat.ranObj a) (SmallAlgCat.domObj q.1))) = q.1 := by
    rw [chainPair_congr hs' hq' _ (projF_refl q), eval_chainPair_self]
  have hb' : leftRestrict (th (SmallAlgCat.domObj q.1) (SmallAlgCat.ranObj a)) q.1
      (leql_th_domObj (SmallAlgCat.ranObj a) q.1) = q.1 := by
    rw [leftRestrict_obj]; exact congrArg Subtype.val hq'
  rw [cpcMul_def]
  calc SmallAlgCat.comp
        (SmallAlgCat.comp (rightRestrict a _ _) (WeakChainedProjCat.eval _) _)
        (leftRestrict _ q.1 _) _
      = SmallAlgCat.comp
          (SmallAlgCat.comp (rightRestrict a q hqa_leqr) q.1
            (by rw [rightRestrict_ran hqa_leqr, SmallAlgCat.Obj.dom_eq]))
          q.1 (by rw [SmallAlgCat.ran_comp, SmallAlgCat.Obj.ran_eq, SmallAlgCat.Obj.dom_eq]) :=
        SmallAlgCat.comp_congr (SmallAlgCat.comp_congr ha' hmid _ _) hb' _ _
    _ = rightRestrict a q hqa_leqr := by
        rw [SmallAlgCat.comp_obj_right, SmallAlgCat.comp_obj_right]
end CPCProduct

/-! ### 2. The DRC-semigroup `drcOfCPC` and its projections (`thm:S`, `prop:PSPCve`) -/

/-- The DRC-semigroup $\mathbf{S}(P, \mathcal{C}, \varepsilon)$ associated to a chained projection
category `C` (`thm:S`). Marked `@[instance_reducible]` so `d` and `r` remain definitionally equal
to `SmallAlgCat.dom` and `SmallAlgCat.ran` at reducible transparency. -/
@[instance_reducible]
noncomputable def drcOfCPC (C : Type u) [ChainedProjCat C] : DRCSemigroup C where
  mul := cpcMul
  mul_assoc := cpcMul_assoc
  d := SmallAlgCat.dom
  r := SmallAlgCat.ran
  d_mul a := (cpcMul_eq_comp (SmallAlgCat.ran_dom a)).trans (SmallAlgCat.dom_comp_self a)
  mul_r a := (cpcMul_eq_comp (SmallAlgCat.dom_ran a).symm).trans (SmallAlgCat.comp_ran_self a)
  d_mul_eq a b := by
    change SmallAlgCat.dom (cpcMul a b) = SmallAlgCat.dom (cpcMul a (SmallAlgCat.dom b))
    rw [dom_cpcMul, dom_cpcMul, SmallAlgCat.domObj_dom]
  r_mul_eq a b := by
    change SmallAlgCat.ran (cpcMul a b) = SmallAlgCat.ran (cpcMul (SmallAlgCat.ran a) b)
    rw [ran_cpcMul, ran_cpcMul, SmallAlgCat.ranObj_ran]
  d_mul_sandwich a b := by
    change SmallAlgCat.dom (cpcMul a b) =
      cpcMul (cpcMul (SmallAlgCat.dom a) (SmallAlgCat.dom (cpcMul a b))) (SmallAlgCat.dom a)
    have hle : SmallAlgCat.domObj (cpcMul a b) ≤ SmallAlgCat.domObj a := by
      rw [domObj_cpcMul]; exact deMap_le_domObj a (SmallAlgCat.domObj b)
    have hle1 : SmallAlgCat.domObj (cpcMul a b) ≤ SmallAlgCat.ranObj (SmallAlgCat.domObj a).1 := by
      rw [SmallAlgCat.ranObj_coe_obj]; exact hle
    have hle2 : SmallAlgCat.domObj (cpcMul a b) ≤ SmallAlgCat.domObj (SmallAlgCat.domObj a).1 := by
      rw [SmallAlgCat.domObj_coe_obj]; exact hle
    have h1 : cpcMul (SmallAlgCat.dom a) (SmallAlgCat.dom (cpcMul a b)) =
        SmallAlgCat.dom (cpcMul a b) := by
      change cpcMul (SmallAlgCat.domObj a).1 (SmallAlgCat.domObj (cpcMul a b)).1 = _
      exact (cpcMul_rightRestrict hle1).trans (rightRestrict_obj _)
    have h2 : cpcMul (SmallAlgCat.dom (cpcMul a b)) (SmallAlgCat.dom a) =
        SmallAlgCat.dom (cpcMul a b) := by
      change cpcMul (SmallAlgCat.domObj (cpcMul a b)).1 (SmallAlgCat.domObj a).1 = _
      exact (cpcMul_leftRestrict hle2).trans (leftRestrict_obj _)
    rw [h1, h2]
  r_mul_sandwich a b := by
    change SmallAlgCat.ran (cpcMul a b) =
      cpcMul (cpcMul (SmallAlgCat.ran b) (SmallAlgCat.ran (cpcMul a b))) (SmallAlgCat.ran b)
    have hle : SmallAlgCat.ranObj (cpcMul a b) ≤ SmallAlgCat.ranObj b := by
      rw [ranObj_cpcMul]; exact thMap_le_ranObj b (SmallAlgCat.ranObj a)
    have hle1 : SmallAlgCat.ranObj (cpcMul a b) ≤ SmallAlgCat.ranObj (SmallAlgCat.ranObj b).1 := by
      rw [SmallAlgCat.ranObj_coe_obj]; exact hle
    have hle2 : SmallAlgCat.ranObj (cpcMul a b) ≤ SmallAlgCat.domObj (SmallAlgCat.ranObj b).1 := by
      rw [SmallAlgCat.domObj_coe_obj]; exact hle
    have h1 : cpcMul (SmallAlgCat.ran b) (SmallAlgCat.ran (cpcMul a b)) =
        SmallAlgCat.ran (cpcMul a b) := by
      change cpcMul (SmallAlgCat.ranObj b).1 (SmallAlgCat.ranObj (cpcMul a b)).1 = _
      exact (cpcMul_rightRestrict hle1).trans (rightRestrict_obj _)
    have h2 : cpcMul (SmallAlgCat.ran (cpcMul a b)) (SmallAlgCat.ran b) =
        SmallAlgCat.ran (cpcMul a b) := by
      change cpcMul (SmallAlgCat.ranObj (cpcMul a b)).1 (SmallAlgCat.ranObj b).1 = _
      exact (cpcMul_leftRestrict hle2).trans (leftRestrict_obj _)
    rw [h1, h2]
  r_d := SmallAlgCat.ran_dom
  d_r := SmallAlgCat.dom_ran

section DRCOfCPCAPI
variable {C : Type u} [ChainedProjCat C]

@[simp, grind =] lemma drcOfCPC_mul (a b : C) :
    @HMul.hMul C C C (@instHMul C (drcOfCPC C).toMul) a b = cpcMul a b := rfl
@[simp, grind =] lemma drcOfCPC_d (a : C) :
    @DRCSemigroup.d C (drcOfCPC C) a = SmallAlgCat.dom a := rfl
@[simp, grind =] lemma drcOfCPC_r (a : C) :
    @DRCSemigroup.r C (drcOfCPC C) a = SmallAlgCat.ran a := rfl

/-- First part of `prop:PSPCve` (set form): the projection set of `drcOfCPC C` is
`{p | dom p = p}`. -/
theorem drcOfCPC_projSet : @projSet C (drcOfCPC C) = {p : C | SmallAlgCat.dom p = p} := rfl

/-- First part of `prop:PSPCve` (subtype form): `Proj` of `drcOfCPC C` is definitionally
`SmallAlgCat.Obj C`. -/
theorem drcOfCPC_proj : @Proj C (drcOfCPC C) = SmallAlgCat.Obj C := rfl

/-- Second part of `prop:PSPCve` (`d`): $D(p \star q) = q\delta_p$ for objects $p, q$. -/
theorem drcOfCPC_d_cpcMul_obj (p q : SmallAlgCat.Obj C) :
    @DRCSemigroup.d C (drcOfCPC C) (cpcMul p.1 q.1) = (de p q).1 := by
  rw [drcOfCPC_d, cpcMul_obj, dom_eval_chainPair]

/-- Second part of `prop:PSPCve` (`r`): $R(p \star q) = p\theta_q$ for objects $p, q$. -/
theorem drcOfCPC_r_cpcMul_obj (p q : SmallAlgCat.Obj C) :
    @DRCSemigroup.r C (drcOfCPC C) (cpcMul p.1 q.1) = (th q p).1 := by
  rw [drcOfCPC_r, cpcMul_obj, ran_eval_chainPair]

/-- Projection algebra identity (`prop:PSPCve`, `prop:CoS (i)`):
$\mathbf{P}(\mathbf{S}(P, \mathcal{C}, \varepsilon)) = P$. -/
theorem drcProjAlg_drcOfCPC :
    @drcProjAlg C (drcOfCPC C) = WeakProjCat.toProjAlg := by
  apply ProjectionAlgebra.ext
  · intro p q; apply SmallAlgCat.Obj.ext
    exact drcOfCPC_r_cpcMul_obj q p
  · intro p q; apply SmallAlgCat.Obj.ext
    exact drcOfCPC_d_cpcMul_obj p q
end DRCOfCPCAPI

/-! ### 3. The functor `bSFunctor : CPCCat ⥤ DRCCat` -/

section BSFunctor
/-- DRC-morphism $\mathbf{S}(\phi)$ between `drcOfCPC C` and `drcOfCPC D` induced by a chained
projection functor `f : CPCHom C D` (`thm:Sfunctor`). -/
noncomputable def bSHom {C : Type u} {D : Type v} [ChainedProjCat C] [ChainedProjCat D]
    (f : CPCHom C D) : @DRCHom C D (drcOfCPC C) (drcOfCPC D) :=
  let _ := drcOfCPC C; let _ := drcOfCPC D
  { toFun := f
    map_d := f.map_dom'
    map_r := f.map_ran'
    map_mul := fun a b ↦ by
      change f (cpcMul a b) = cpcMul (f a) (f b)
      have hp' : f.toFunctor.vMap (de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b)) =
          de (SmallAlgCat.ranObj (f a)) (SmallAlgCat.domObj (f b)) := by
        rw [f.map_de_obj', f.toFunctor.vMap_ranObj, f.toFunctor.vMap_domObj]
        rfl
      have hq' : f.toFunctor.vMap (th (SmallAlgCat.domObj b) (SmallAlgCat.ranObj a)) =
          th (SmallAlgCat.domObj (f b)) (SmallAlgCat.ranObj (f a)) := by
        rw [f.map_th_obj', f.toFunctor.vMap_domObj, f.toFunctor.vMap_ranObj]
        rfl
      have ha' : f (rightRestrict a (de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b))
          (leqr_de_ranObj a (SmallAlgCat.domObj b))) =
          rightRestrict (f a) (de (SmallAlgCat.ranObj (f a)) (SmallAlgCat.domObj (f b)))
            (leqr_de_ranObj (f a) (SmallAlgCat.domObj (f b))) := by
        have hrr := f.toBiorderedHom.map_rightRestrict (leqr_de_ranObj a (SmallAlgCat.domObj b))
          (by rw [SmallAlgCat.Functor.vMap_val, ← f.toBiorderedHom.map_ran']
              exact f.toBiorderedHom.map_leqr' (leqr_de_ranObj a (SmallAlgCat.domObj b)))
        exact hrr.trans (rightRestrict_congr rfl hp' _ _)
      have hmid : f (WeakChainedProjCat.eval
          (chainPair (projF_de_th (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b)))) =
          WeakChainedProjCat.eval
            (chainPair (projF_de_th (SmallAlgCat.ranObj (f a)) (SmallAlgCat.domObj (f b)))) := by
        rw [f.map_eval_chainPair]
        exact congrArg WeakChainedProjCat.eval (chainPair_congr hp' hq' _ _)
      have hb' : f (leftRestrict (th (SmallAlgCat.domObj b) (SmallAlgCat.ranObj a)) b
          (leql_th_domObj (SmallAlgCat.ranObj a) b)) =
          leftRestrict (th (SmallAlgCat.domObj (f b)) (SmallAlgCat.ranObj (f a))) (f b)
            (leql_th_domObj (SmallAlgCat.ranObj (f a)) (f b)) := by
        have hlr := f.toBiorderedHom.map_leftRestrict (leql_th_domObj (SmallAlgCat.ranObj a) b)
          (by rw [SmallAlgCat.Functor.vMap_val, ← f.toBiorderedHom.map_dom']
              exact f.toBiorderedHom.map_leql' (leql_th_domObj (SmallAlgCat.ranObj a) b))
        exact hlr.trans (leftRestrict_congr hq' rfl _ _)
      rw [cpcMul_def a b, cpcMul_def (f a) (f b), f.map_comp']
      exact SmallAlgCat.comp_congr
        ((f.map_comp' _).trans (SmallAlgCat.comp_congr ha' hmid _ _)) hb' _ _ }

@[simp, grind =] lemma bSHom_apply {C : Type u} {D : Type v} [ChainedProjCat C] [ChainedProjCat D]
    (f : CPCHom C D) (a : C) : bSHom f a = f a := rfl

/-- The functor $\mathbf{S} : \mathbf{CPC} \to \mathbf{DRC}$ sending each chained projection
category `C` to `drcOfCPC C` (`thm:Sfunctor`). -/
noncomputable def bSFunctor : CPCCat.{u} ⥤ DRCCat.{u} where
  obj C := @DRCCat.of C.carrier (drcOfCPC C.carrier)
  map {C D} f := @DRCCat.ofHom C.carrier D.carrier (drcOfCPC C.carrier) (drcOfCPC D.carrier)
    (bSHom f.hom)
  map_id _ := DRCCat.ext fun _ ↦ rfl
  map_comp _ _ := DRCCat.ext fun _ ↦ rfl

/-- The underlying carrier of `bSFunctor.obj C` is `C`. -/
lemma bSFunctor_obj_carrier (C : CPCCat.{u}) : (bSFunctor.obj C : Type u) = C := rfl

@[simp, grind =] lemma bSFunctor_map_apply {C D : CPCCat.{u}} (f : C ⟶ D) (a : C) :
    (bSFunctor.map f) a = f a := rfl
end BSFunctor

/-! ### 4. Round-trip identities (`prop:CoS`, `prop:SoC`) and category isomorphism (`thm:iso`) -/

section PropCoS
private lemma smallAlgCat_ext {C : Type u} {s₁ s₂ : SmallAlgCat C}
    (hdom : s₁.dom = s₂.dom) (hran : s₁.ran = s₂.ran) (hcomp : HEq s₁.comp s₂.comp) :
    s₁ = s₂ := by
  cases s₁; cases s₂; dsimp only at hdom hran hcomp; subst hdom hran; cases hcomp; rfl

private lemma biorderedCat_ext {C : Type u} {b₁ b₂ : BiorderedCat C}
    (hsa : b₁.toSmallAlgCat = b₂.toSmallAlgCat)
    (hleql : ∀ a b : C, @LeftOrderedCat.leql C b₁.toLeftOrderedCat a b ↔
      @LeftOrderedCat.leql C b₂.toLeftOrderedCat a b)
    (hleqr : ∀ a b : C, @RightOrderedCat.leqr C b₁.toRightOrderedCat a b ↔
      @RightOrderedCat.leqr C b₂.toRightOrderedCat a b) : b₁ = b₂ := by
  have hl : b₁.toLeftOrderedCat.leql = b₂.toLeftOrderedCat.leql :=
    funext fun a ↦ funext fun b ↦ propext (hleql a b)
  have hr : b₁.toRightOrderedCat.leqr = b₂.toRightOrderedCat.leqr :=
    funext fun a ↦ funext fun b ↦ propext (hleqr a b)
  cases b₁; cases b₂
  rename_i toLO₁ _ _ _ _ _ _ _ _ _ toLO₂ _ _ _ _ _ _ _ _ _
  cases toLO₁; cases toLO₂
  subst hsa hl hr; rfl

private lemma pathCat_heq_head_tail {P : Type u} {pa₁ pa₂ : ProjectionAlgebra P}
    (hpa : pa₁ = pa₂) (a₁ : @PathCat P pa₁) (a₂ : @PathCat P pa₂) (ha : HEq a₁ a₂) :
    @PathCat.head P pa₁ a₁ = @PathCat.head P pa₂ a₂ ∧
      @PathCat.tail P pa₁ a₁ = @PathCat.tail P pa₂ a₂ := by
  subst hpa; cases ha; exact ⟨rfl, rfl⟩

private lemma evalMap_heq_of_eq {C : Type u} {p₁ p₂ : ProjCat C} (hp : p₁ = p₂)
    (e₁ : @EvalMap C p₁) (e₂ : @EvalMap C p₂)
    (h : ∀ (a₁ : @PathCat (@SmallAlgCat.Obj C p₁.toSmallAlgCat) p₁.toProjAlg)
      (a₂ : @PathCat (@SmallAlgCat.Obj C p₂.toSmallAlgCat) p₂.toProjAlg),
      HEq a₁ a₂ → e₁ (@chainMk _ p₁.toProjAlg a₁) = e₂ (@chainMk _ p₂.toProjAlg a₂)) :
    HEq e₁ e₂ := by
  subst hp
  exact heq_of_eq (EvalMap.ext fun α ↦ Quotient.inductionOn α fun a ↦ h a a HEq.rfl)

section CoSProof
variable {C : Type u} [c : ChainedProjCat C]

private lemma foldl_cpcMul_shift (a b : C) (ps : List (SmallAlgCat.Obj C)) :
    ps.foldl (fun x (q : SmallAlgCat.Obj C) ↦ cpcMul x q.1) (cpcMul a b) =
      cpcMul a (ps.foldl (fun x (q : SmallAlgCat.Obj C) ↦ cpcMul x q.1) b) := by
  induction ps generalizing b with
  | nil => rfl
  | cons q ps ih => simp only [List.foldl_cons, cpcMul_assoc]; exact ih (cpcMul b q.1)

private lemma cpcMul_obj_self (p : SmallAlgCat.Obj C) : cpcMul p.1 p.1 = p.1 := by
  rw [cpcMul_obj, chainPair_congr (ProjectionAlgebra.de_self p) (ProjectionAlgebra.th_self p) _
    (projF_refl p), eval_chainPair_self]

/-- Evaluation of any path representative `[p₁, …, pₖ]` equals the iterated `cpcMul` product
$p_1 \star \cdots \star p_k$ (`prop:CoS (iii)`). -/
theorem eval_chainMk_eq_foldl_cpcMul (a : PathCat (SmallAlgCat.Obj C)) :
    WeakChainedProjCat.eval (chainMk a) =
      a.tail.foldl (fun x (q : SmallAlgCat.Obj C) ↦ cpcMul x q.1) a.head.1 := by
  rcases a with ⟨p₁, ps, hc⟩
  induction ps generalizing p₁ with
  | nil =>
    change WeakChainedProjCat.eval (chainOf p₁) = p₁.1
    exact WeakChainedProjCat.eval.map_chainOf' p₁
  | cons p₂ qs ih =>
    have hsplit : (⟨p₁, p₂ :: qs, hc⟩ : PathCat (SmallAlgCat.Obj C)) =
        SmallAlgCat.comp (PathCat.pair hc.1) ⟨p₂, qs, hc.2⟩ rfl := rfl
    have hchain : chainMk (⟨p₁, p₂ :: qs, hc⟩ : PathCat (SmallAlgCat.Obj C)) =
        SmallAlgCat.comp (chainPair hc.1) (chainMk ⟨p₂, qs, hc.2⟩) rfl :=
      (congrArg chainMk hsplit).trans
        (chainCat_comp_chainMk_of (a := PathCat.pair hc.1) (b := ⟨p₂, qs, hc.2⟩) rfl rfl).symm
    have hpair : WeakChainedProjCat.eval (chainPair hc.1) = cpcMul p₁.1 p₂.1 := by
      rw [cpcMul_obj]
      exact congrArg WeakChainedProjCat.eval (chainPair_congr hc.1.1 hc.1.2 _ _)
    calc WeakChainedProjCat.eval (chainMk ⟨p₁, p₂ :: qs, hc⟩)
        = WeakChainedProjCat.eval.toBiorderedHom
            (SmallAlgCat.comp (chainPair hc.1) (chainMk ⟨p₂, qs, hc.2⟩) rfl) := by
          rw [hchain]; rfl
      _ = SmallAlgCat.comp (WeakChainedProjCat.eval (chainPair hc.1))
            (WeakChainedProjCat.eval (chainMk ⟨p₂, qs, hc.2⟩)) _ :=
          WeakChainedProjCat.eval.toBiorderedHom.map_comp' rfl
      _ = cpcMul (WeakChainedProjCat.eval (chainPair hc.1))
            (WeakChainedProjCat.eval (chainMk ⟨p₂, qs, hc.2⟩)) := (cpcMul_eq_comp _).symm
      _ = cpcMul (cpcMul p₁.1 p₂.1)
            (qs.foldl (fun x (q : SmallAlgCat.Obj C) ↦ cpcMul x q.1) p₂.1) := by
          rw [hpair, ih p₂ hc.2]
      _ = cpcMul p₁.1
            (qs.foldl (fun x (q : SmallAlgCat.Obj C) ↦ cpcMul x q.1) (cpcMul p₂.1 p₂.1)) := by
          rw [cpcMul_assoc, foldl_cpcMul_shift]
      _ = (p₂ :: qs).foldl (fun x (q : SmallAlgCat.Obj C) ↦ cpcMul x q.1) p₁.1 := by
          rw [cpcMul_obj_self, ← foldl_cpcMul_shift, List.foldl_cons]

/-- Biordered category identity (`prop:CoS (ii)`):
$\mathcal{C}(\mathbf{S}(P, \mathcal{C}, \varepsilon)) = \mathcal{C}$. -/
theorem catOfDRC_drcOfCPC : @catOfDRC C (drcOfCPC C) = c.toBiorderedCat := by
  have hsa : (@catOfDRC C (drcOfCPC C)).toSmallAlgCat = c.toSmallAlgCat :=
    smallAlgCat_ext rfl rfl (heq_of_eq (funext fun a ↦ funext fun b ↦ funext fun h ↦
      cpcMul_eq_comp h))
  refine biorderedCat_ext hsa (fun a b ↦ ?_) (fun a b ↦ ?_)
  · rw [@catOfDRC_leql_iff C (drcOfCPC C), leql_iff_leftRestrict.2]
    have hproj : @projLE C (drcOfCPC C) (SmallAlgCat.dom a) (SmallAlgCat.dom b) ↔
        SmallAlgCat.domObj a ≤ SmallAlgCat.domObj b := by
      have h1 := @drcProjAlg_paLE_iff C (drcOfCPC C) (SmallAlgCat.domObj a) (SmallAlgCat.domObj b)
      rw [drcProjAlg_drcOfCPC] at h1
      exact h1.symm.trans (WeakProjCat.obj_le_iff_paLE _ _).symm
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hproj.mp h1, h2.trans (cpcMul_leftRestrict (hproj.mp h1))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hproj.mpr h1, h2.trans (cpcMul_leftRestrict h1).symm⟩⟩
  · rw [@catOfDRC_leqr_iff C (drcOfCPC C), leqr_iff_rightRestrict.2]
    have hproj : @projLE C (drcOfCPC C) (SmallAlgCat.ran a) (SmallAlgCat.ran b) ↔
        SmallAlgCat.ranObj a ≤ SmallAlgCat.ranObj b := by
      have h1 := @drcProjAlg_paLE_iff C (drcOfCPC C) (SmallAlgCat.ranObj a) (SmallAlgCat.ranObj b)
      rw [drcProjAlg_drcOfCPC] at h1
      exact h1.symm.trans (WeakProjCat.obj_le_iff_paLE _ _).symm
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hproj.mp h1, h2.trans (cpcMul_rightRestrict (hproj.mp h1))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hproj.mpr h1, h2.trans (cpcMul_rightRestrict h1).symm⟩⟩

/-- Round-trip identity on chained projection categories (`prop:CoS`):
$\mathbf{C}(\mathbf{S}(P, \mathcal{C}, \varepsilon)) = (P, \mathcal{C}, \varepsilon)$. -/
theorem drcChainedProjCat_drcOfCPC : @drcChainedProjCat C (drcOfCPC C) = c := by
  have hbc : @catOfDRC C (drcOfCPC C) = c.toBiorderedCat := catOfDRC_drcOfCPC
  have hpa : @drcProjAlg C (drcOfCPC C) = c.toProjAlg := drcProjAlg_drcOfCPC
  have hpc : @drcProjCat C (drcOfCPC C) = c.toProjCat := ProjCat.ext hbc (heq_of_eq hpa)
  refine ChainedProjCat.ext hbc (heq_of_eq hpa) (evalMap_heq_of_eq hpc _ _ fun a₁ a₂ ha ↦ ?_)
  obtain ⟨hhead, htail⟩ := pathCat_heq_head_tail hpa a₁ a₂ ha
  change @drcEval C (drcOfCPC C) (@chainMk _ (@drcProjAlg C (drcOfCPC C)) a₁) =
    WeakChainedProjCat.eval (chainMk a₂)
  rw [@drcEval_chainMk C (drcOfCPC C), eval_chainMk_eq_foldl_cpcMul, hhead, htail]; rfl
end CoSProof
end PropCoS

section PropSoC
variable {S : Type u} [s : DRCSemigroup S]

/-- Projection product factorization (`\eqref{eq:DpqRpq}`):
$D(pq) \cdot R(pq) = pq$ for any projections $p, q \in \mathbf{P}(S)$. -/
theorem d_mul_r_mul_eq_mul (p q : Proj S) :
    DRCSemigroup.d (p.1 * q.1) * DRCSemigroup.r (p.1 * q.1) = p.1 * q.1 :=
  calc DRCSemigroup.d (p.1 * q.1) * DRCSemigroup.r (p.1 * q.1)
      = (DRCSemigroup.d (p.1 * q.1) * p.1) * (q.1 * DRCSemigroup.r (p.1 * q.1)) := by
        rw [← (d_proj_mul p.2 q.1).2, ← (r_mul_proj q.2 p.1).1]
    _ = DRCSemigroup.d (p.1 * q.1) * ((p.1 * q.1) * DRCSemigroup.r (p.1 * q.1)) := by
        simp only [mul_assoc]
    _ = p.1 * q.1 := by rw [DRCSemigroup.mul_r, DRCSemigroup.d_mul]

/-- Round-trip identity on DRC-semigroups (`prop:SoC`): $\mathbf{S}(\mathbf{C}(S)) = S$. -/
theorem drcOfCPC_drcChainedProjCat : @drcOfCPC S (drcChainedProjCat S) = s := by
  refine DRCSemigroup.ext (fun a b ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let _ := drcChainedProjCat S
  change cpcMul a b = a * b
  set p := SmallAlgCat.ranObj a
  set q := SmallAlgCat.domObj b
  set p' := de p q
  set q' := th q p
  have hp'q' : p'.1 * q'.1 = p.1 * q.1 := d_mul_r_mul_eq_mul p q
  rw [cpcMul_def, catOfDRC_comp, catOfDRC_comp, catOfDRC_rightRestrict, catOfDRC_leftRestrict]
  change (a * p'.1) * drcEval S (chainPair (projF_de_th p q)) * (q'.1 * b) = a * b
  rw [drcEval_chainPair]
  calc (a * p'.1) * (p'.1 * q'.1) * (q'.1 * b)
      = a * ((p'.1 * p'.1) * (q'.1 * q'.1)) * b := by simp only [mul_assoc]
    _ = a * (p'.1 * q'.1) * b := by rw [Proj.mul_self p', Proj.mul_self q']
    _ = (a * p.1) * (q.1 * b) := by rw [hp'q']; simp only [mul_assoc]
    _ = a * b := by
        rw [SmallAlgCat.ranObj_val, SmallAlgCat.domObj_val, catOfDRC_ran, catOfDRC_dom,
          DRCSemigroup.mul_r, DRCSemigroup.d_mul]
end PropSoC

section CategoryIsomorphism
private lemma drcCat_hom_heq_of_str {α β : Type u} {s₁ s₂ : DRCSemigroup α}
    {t₁ t₂ : DRCSemigroup β} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (f₁ : @DRCCat.of α s₁ ⟶ @DRCCat.of β t₁) (f₂ : @DRCCat.of α s₂ ⟶ @DRCCat.of β t₂)
    (h : ∀ a : α, f₁.hom a = f₂.hom a) : HEq f₁ f₂ := by
  subst hs ht; exact heq_of_eq (DRCCat.ext h)

private lemma cpcCat_hom_heq_of_str {α β : Type u} {c₁ c₂ : ChainedProjCat α}
    {d₁ d₂ : ChainedProjCat β} (hc : c₁ = c₂) (hd : d₁ = d₂)
    (f₁ : @CPCCat.of α c₁ ⟶ @CPCCat.of β d₁) (f₂ : @CPCCat.of α c₂ ⟶ @CPCCat.of β d₂)
    (h : ∀ a : α, f₁.hom a = f₂.hom a) : HEq f₁ f₂ := by
  subst hc hd; exact heq_of_eq (CPCCat.ext h)

/-- Strict left-inverse functor equality (`thm:iso`):
$\mathbf{S} \circ \mathbf{C} = \mathrm{id}_{\mathbf{DRC}}$. -/
theorem bCFunctor_comp_bSFunctor : bCFunctor.{u} ⋙ bSFunctor.{u} = 𝟭 DRCCat.{u} :=
  Functor.hext
    (fun S ↦ by
      cases S; rename_i α str
      exact congrArg (fun inst ↦ @DRCCat.mk α inst) (@drcOfCPC_drcChainedProjCat α str))
    (fun {S T} f ↦ by
      cases S; cases T; rename_i α sS β sT
      exact drcCat_hom_heq_of_str (@drcOfCPC_drcChainedProjCat α sS)
        (@drcOfCPC_drcChainedProjCat β sT) _ _ fun _ ↦ rfl)

/-- Strict right-inverse functor equality (`thm:iso`):
$\mathbf{C} \circ \mathbf{S} = \mathrm{id}_{\mathbf{CPC}}$. -/
theorem bSFunctor_comp_bCFunctor : bSFunctor.{u} ⋙ bCFunctor.{u} = 𝟭 CPCCat.{u} :=
  Functor.hext
    (fun C ↦ by
      cases C; rename_i α str
      exact congrArg (fun inst ↦ @CPCCat.mk α inst) (@drcChainedProjCat_drcOfCPC α str))
    (fun {C D} f ↦ by
      cases C; cases D; rename_i α cC β cD
      exact cpcCat_hom_heq_of_str (@drcChainedProjCat_drcOfCPC α cC)
        (@drcChainedProjCat_drcOfCPC β cD) _ _ fun _ ↦ rfl)

/-- Categorical equivalence between `DRCCat.{u}` and `CPCCat.{u}` induced by the strict
isomorphism `bCFunctor` / `bSFunctor` (`thm:iso`). -/
noncomputable def drcEquivCPC : DRCCat.{u} ≌ CPCCat.{u} where
  functor := bCFunctor
  inverse := bSFunctor
  unitIso := (eqToIso bCFunctor_comp_bSFunctor).symm
  counitIso := eqToIso bSFunctor_comp_bCFunctor
  functor_unitIso_comp S := by
    simp only [Iso.symm_hom, eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans,
      eqToHom_refl]

@[simp] lemma drcEquivCPC_functor : drcEquivCPC.{u}.functor = bCFunctor.{u} := rfl
@[simp] lemma drcEquivCPC_inverse : drcEquivCPC.{u}.inverse = bSFunctor.{u} := rfl

/-- `bCFunctor` is an equivalence of categories (`thm:iso`). -/
noncomputable instance instIsEquivalenceBCFunctor : bCFunctor.{u}.IsEquivalence :=
  drcEquivCPC.isEquivalence_functor

/-- `bSFunctor` is an equivalence of categories (`thm:iso`). -/
noncomputable instance instIsEquivalenceBSFunctor : bSFunctor.{u}.IsEquivalence :=
  drcEquivCPC.isEquivalence_inverse

/-- `bCFunctor` is fully faithful (`thm:iso`). -/
noncomputable def bCFunctorFullyFaithful : bCFunctor.{u}.FullyFaithful :=
  drcEquivCPC.fullyFaithfulFunctor

/-- `bSFunctor` is fully faithful (`thm:iso`). -/
noncomputable def bSFunctorFullyFaithful : bSFunctor.{u}.FullyFaithful :=
  drcEquivCPC.fullyFaithfulInverse
end CategoryIsomorphism

/-! ### 5. Concrete nontrivial witness on `RectBandTwo` -/

namespace RectBandTwo
/-- Concrete non-Ehresmann witness on `RectBandTwo`: both round-trip identities hold on
`RectBandTwo` and `drcChainedProjCat RectBandTwo`, while the projections `p = (0, 0)`,
`s = (1, 1)` and morphism `b = (1, 0)` satisfy `dom b ≠ ran b`, `p * s ≠ s * p`, and nontrivial
non-commuting `cpcMul` products agreeing with the semigroup multiplication. -/
theorem exists_nontrivial_correspondence_rectBandTwo :
    let _ := drcChainedProjCat RectBandTwo
    @drcOfCPC RectBandTwo (drcChainedProjCat RectBandTwo) = RectBandTwo.instDRCSemigroup ∧
    @drcChainedProjCat RectBandTwo (@drcOfCPC RectBandTwo (drcChainedProjCat RectBandTwo)) =
      drcChainedProjCat RectBandTwo ∧
    ∃ (p s : Proj RectBandTwo) (b : RectBandTwo),
      SmallAlgCat.dom b ≠ SmallAlgCat.ran b ∧
      p.1 * s.1 ≠ s.1 * p.1 ∧
      cpcMul p.1 s.1 = p.1 * s.1 ∧
      cpcMul p.1 s.1 ≠ cpcMul s.1 p.1 ∧
      cpcMul b s.1 = b * s.1 ∧
      cpcMul b s.1 ≠ b := by
  let _ := drcChainedProjCat RectBandTwo
  have hmul : ∀ x y : RectBandTwo, cpcMul x y = x * y := fun x y ↦
    congrArg (fun (S : DRCSemigroup RectBandTwo) ↦ S.mul x y)
      (@drcOfCPC_drcChainedProjCat RectBandTwo RectBandTwo.instDRCSemigroup)
  refine ⟨drcOfCPC_drcChainedProjCat, drcChainedProjCat_drcOfCPC,
    ⟨⟨0, 0⟩, rfl⟩, ⟨⟨1, 1⟩, rfl⟩, ⟨1, 0⟩, ?_, by decide, hmul _ _, ?_, hmul _ _, ?_⟩
  · simp only [catOfDRC_dom, catOfDRC_ran]; decide
  · rw [hmul, hmul]; decide
  · rw [hmul]; decide
end RectBandTwo

end Papers.arxiv_2411_06633
