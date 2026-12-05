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

public import Papers.arxiv_2411_06633.DRCSemigroup

/-!
# Projection Algebras

Formalization of projection algebras `(P, th, de)` satisfying axioms `(P1)`–`(P5)`, opposite duality
`DualProjAlg`, equivalence with Jones' binary axioms `(LP1)`–`(LP4)`, `(RP1)`–`(RP4)`, and
`(PA1)`–`(PA2)`, the projection algebra `drcProjAlg S` of a DRC-semigroup, derived laws
`(P6)`–`(P10)`, the natural partial order `paLE`, the `projF` relation, projection chains and
products (`lem:pkql`, `cor:thp=thq`, `lem:Dpp`), the concrete category `PACat`, the functor
`projAlgFunctor : DRCCat ⥤ PACat`, and a concrete non-commuting witness on `RectBandTwo`.

## Main declarations

- **Axioms and duality**: `ProjectionAlgebra`, `ProjectionAlgebra.ext`,
  `ProjectionAlgebra.th_comp_th_th`, `ProjectionAlgebra.de_comp_th`,
  `ProjectionAlgebra.th_comp_th_de`, `ProjectionAlgebra.de_comp_de_de`,
  `ProjectionAlgebra.th_comp_de`, `ProjectionAlgebra.de_comp_de_th`,
  `DualProjAlg`, `DualProjAlg.instProjectionAlgebraDual`.
- **Jones' binary formulation**: `paMul`, `paStar`, `paMul_self`,
  `paMul_paMul_self`, `paMul_paMul_right`, `paMul_paMul_left`,
  `paStar_self`, `paStar_paStar_self`, `paStar_paStar_left`,
  `paStar_paStar_right`, `paStar_paMul_self`, `paMul_paStar_self`,
  `paStar_paMul_paStar`, `paMul_paStar_paMul`,
  `ProjectionAlgebra.ofJonesBinary`, `IsJonesBinaryProjAlg`,
  `isJonesBinaryProjAlg_paMul_paStar`, `jones_lp4_of_axioms`,
  `jones_rp4_of_axioms`, `isJonesBinaryProjAlg_iff_exists_projectionAlgebra`.
- **Derived laws `(P6)`–`(P10)`**: `eq_th_of_self_eq_th`,
  `eq_de_of_self_eq_de`, `th_th`, `th_comp_th`,
  `th_th_eq_comp_left`, `th_th_eq_comp_right`, `th_right_th`,
  `th_de_th`, `de_th_th`, `de_de`, `de_comp_de`,
  `de_de_eq_comp_left`, `de_de_eq_comp_right`, `de_right_de`,
  `de_th_de`, `th_de_de`.
- **Natural partial order**: `paLE`, `paLE_tfae`, `paPartialOrder`,
  `range_th_eq_ic`, `range_de_eq_ic`, `paLE_imp_th_comp`,
  `paLE_imp_de_comp`, `drcProjAlg_paLE_iff`.
- **Relation `projF` and chains**: `projF`, `projF_refl`,
  `projF_de_th`, `th_comp_eq_th_de_th`, `de_comp_eq_de_de_th`,
  `de_eq_self_of_paLE_projF`, `th_eq_self_of_projF_paLE`,
  `projF_th_of_projF_paLE`, `projF_de_of_projF_paLE`,
  `IsProjChain`, `IsProjChain.append`, `chainLast`,
  `thChain`, `deChain`, `pathDelta`, `pathTheta`,
  `thChain_chainLast_eq`, `deChain_head_eq`,
  `th_eq_iff_de_eq_iff_eq`, `th_inj`, `de_inj`.
- **DRC-semigroup bridge and category `PACat`**: `drcProjAlg`, `d_foldl_proj`,
  `r_foldl_proj`, `d_foldl_proj_of_isProjChain`,
  `r_foldl_proj_of_isProjChain`, `PAHom`, `PAEquiv`,
  `PACat`, `bPHom`, `projAlgFunctor`.
- **Witness**: `RectBandTwo.exists_nontrivial_projF_rectBandTwo`.

## Source correspondence

- `DRC.tex`, Sections 4.1–4.2 (`\label{sect:P}`, lines 986–1321):
  - `\label{defn:P}` (lines 1001–1017): `ProjectionAlgebra`, `ProjectionAlgebra.ext`, `(P1)`–`(P5)`
  - Opposite duality (line 1020): `DualProjAlg`, `DualProjAlg.instProjectionAlgebraDual`
  - `\label{rem:unary}` (lines 1023–1055): `paMul`, `paStar`, `ProjectionAlgebra.ofJonesBinary`,
    `IsJonesBinaryProjAlg`, `isJonesBinaryProjAlg_iff_exists_projectionAlgebra`,
    `(LP1)`–`(LP4)`, `(RP1)`–`(RP4)`, `(PA1)`–`(PA2)`
  - `\label{defn:PS}` (lines 1062–1072): `drcProjAlg`, `drcProjAlg_paLE_iff`, `drcProjAlg_projF_iff`
  - `\label{lem:leqleqF}` (lines 1076–1087): `eq_th_of_self_eq_th`, `eq_de_of_self_eq_de`
  - `\label{lem:P}`, `\label{rem:P7}` (lines 1098–1137): `(P6)`–`(P10)` (`th_th` through `th_de_de`)
    and `(LP4)`/`(RP4)`
  - `\label{lem:leqP}`, `\eqref{eq:leqP}` (lines 1143–1186): `paLE`, `paLE_tfae`,
    `paPartialOrder`, `range_th_eq_ic`, `range_de_eq_ic`
  - `\label{lem:thpthq}` (lines 1189–1195): `paLE_imp_th_comp`, `paLE_imp_de_comp`
  - `\label{defn:F}` (lines 1199–1205): `projF`, `projF_refl`
  - `\label{lem:p'q'}` (lines 1209–1229): `projF_de_th`, `th_comp_eq_th_de_th`,
    `de_comp_eq_de_de_th`, `de_eq_self_of_paLE_projF`, `th_eq_self_of_projF_paLE`,
    `projF_reduced_pair`
  - `\label{cor:pqrs}` (lines 1233–1239): `projF_th_of_projF_paLE`, `projF_de_of_projF_paLE`
  - `\label{lem:pkql}` (lines 1244–1258, with $q_1 \mathcal{F} \cdots \mathcal{F} q_l$ on line
    1245): `IsProjChain`, `chainLast`, `thChain`, `deChain`, `thChain_chainLast_eq`,
    `deChain_head_eq`
  - `\label{cor:thp=thq}` (lines 1262–1264): `th_eq_iff_de_eq_iff_eq`, `th_inj`, `de_inj`
  - `\label{lem:Dpp}` (lines 1270–1286): `pathDelta`, `pathTheta`, `d_foldl_proj`, `r_foldl_proj`,
    `d_foldl_proj_of_isProjChain`, `r_foldl_proj_of_isProjChain`
  - `\label{defn:PA}` (lines 1293–1298): `PAHom`, `PAEquiv`, `PACat`
  - `\label{prop:Pfunc}` (lines 1302–1320): `bPHom`, `projAlgFunctor`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory

universe u v w

/-! ### 1. Projection algebras `(P1)`–`(P5)` and opposite duality -/

/-- A projection algebra: a carrier `P` equipped with families of unary operations `th`
(`th p q` representing $q\theta_p$) and `de` (`de p q` representing $q\delta_p$) satisfying
axioms `(P1)`–`(P5)` and their duals. -/
class ProjectionAlgebra (P : Type u) where
  /-- Right projection action `th p q` ($q\theta_p$). -/ th : P → P → P
  /-- Left projection action `de p q` ($q\delta_p$). -/ de : P → P → P
  /-- `(P1)`: $p\theta_p = p$. -/ th_self : ∀ p : P, th p p = p
  /-- `(P2)`: $p\theta_{q\theta_p} = q\theta_p$. -/ th_th_self : ∀ p q : P, th (th p q) p = th p q
  /-- `(P3)`: $(t\theta_q)\theta_{q\theta_p} = (t\theta_q)\theta_p$. -/
  th_th_th : ∀ p q t : P, th (th p q) (th q t) = th p (th q t)
  /-- `(P4)`: $(t\theta_p)\delta_p = t\theta_p$. -/ de_th : ∀ p t : P, de p (th p t) = th p t
  /-- `(P5)`: $(t\theta_{p\delta_q})\theta_p = (t\theta_q)\theta_p$. -/
  th_th_de : ∀ p q t : P, th p (th (de q p) t) = th p (th q t)
  /-- Dual `(P1)`: $p\delta_p = p$. -/ de_self : ∀ p : P, de p p = p
  /-- Dual `(P2)`: $p\delta_{q\delta_p} = q\delta_p$. -/
  de_de_self : ∀ p q : P, de (de p q) p = de p q
  /-- Dual `(P3)`: $(t\delta_q)\delta_{q\delta_p} = (t\delta_q)\delta_p$. -/
  de_de_de : ∀ p q t : P, de (de p q) (de q t) = de p (de q t)
  /-- Dual `(P4)`: $(t\delta_p)\theta_p = t\delta_p$. -/ th_de : ∀ p t : P, th p (de p t) = de p t
  /-- Dual `(P5)`: $(t\delta_{p\theta_q})\delta_p = (t\delta_q)\delta_p$. -/
  de_de_th : ∀ p q t : P, de p (de (th q p) t) = de p (de q t)

attribute [simp, grind =] ProjectionAlgebra.th_self ProjectionAlgebra.de_self
  ProjectionAlgebra.th_th_self ProjectionAlgebra.de_de_self
  ProjectionAlgebra.de_th ProjectionAlgebra.th_de

namespace ProjectionAlgebra
/-- Extensionality for `ProjectionAlgebra` structures on the same carrier `P`. -/
@[ext] theorem ext {P : Type u} {a₁ a₂ : ProjectionAlgebra P}
    (hth : ∀ p q : P, a₁.th p q = a₂.th p q)
    (hde : ∀ p q : P, a₁.de p q = a₂.de p q) : a₁ = a₂ := by
  have hth' : a₁.th = a₂.th := funext fun p ↦ funext (hth p)
  have hde' : a₁.de = a₂.de := funext fun p ↦ funext (hde p)
  cases a₁; cases a₂; dsimp only at hth' hde'; subst hth' hde'; rfl

section CompAxioms
variable {P : Type u} [ProjectionAlgebra P]
/-- Composition form of `(P3)`: $\theta_q\theta_{q\theta_p} = \theta_q\theta_p$. -/
theorem th_comp_th_th (p q : P) : th (th p q) ∘ th q = th p ∘ th q := funext (th_th_th p q)
/-- Composition form of `(P4)`: $\theta_p\delta_p = \theta_p$. -/
theorem de_comp_th (p : P) : de p ∘ th p = th p := funext (de_th p)
/-- Composition form of `(P5)`: $\theta_{p\delta_q}\theta_p = \theta_q\theta_p$. -/
theorem th_comp_th_de (p q : P) : th p ∘ th (de q p) = th p ∘ th q := funext (th_th_de p q)
/-- Dual composition form of `(P3)`: $\delta_q\delta_{q\delta_p} = \delta_q\delta_p$. -/
theorem de_comp_de_de (p q : P) : de (de p q) ∘ de q = de p ∘ de q := funext (de_de_de p q)
/-- Dual composition form of `(P4)`: $\delta_p\theta_p = \delta_p$. -/
theorem th_comp_de (p : P) : th p ∘ de p = de p := funext (th_de p)
/-- Dual composition form of `(P5)`: $\delta_{p\theta_q}\delta_p = \delta_q\delta_p$. -/
theorem de_comp_de_th (p q : P) : de p ∘ de (th q p) = de p ∘ de q := funext (de_de_th p q)
end CompAxioms
end ProjectionAlgebra

open ProjectionAlgebra (th de)

/-- Opposite-duality wrapper on a projection algebra `P`, interchanging `th` and `de`. -/
@[ext] structure DualProjAlg (P : Type u) : Type u where
  /-- Construct an element of `DualProjAlg P`. -/ ofDual ::
  /-- Extract the underlying element of `P`. -/ toDual : P

namespace DualProjAlg
@[simp] lemma toDual_ofDual {P : Type u} (p : P) : (ofDual p).toDual = p := rfl
@[simp] lemma ofDual_toDual {P : Type u} (p : DualProjAlg P) : ofDual p.toDual = p := rfl
/-- Injectivity of `DualProjAlg.ofDual`. -/
lemma ofDual_injective {P : Type u} : Function.Injective (ofDual : P → DualProjAlg P) :=
  fun _ _ h ↦ congrArg toDual h
/-- Injectivity of `DualProjAlg.toDual`. -/
lemma toDual_injective {P : Type u} : Function.Injective (toDual : DualProjAlg P → P) :=
  fun _ _ h ↦ DualProjAlg.ext h

/-- Dual projection algebra structure on `DualProjAlg P` swapping `th` and `de`. -/
instance instProjectionAlgebraDual {P : Type u} [ProjectionAlgebra P] :
    ProjectionAlgebra (DualProjAlg P) where
  th p q := ofDual (de p.toDual q.toDual); de p q := ofDual (th p.toDual q.toDual)
  th_self p := DualProjAlg.ext (ProjectionAlgebra.de_self p.toDual)
  th_th_self p q := DualProjAlg.ext (ProjectionAlgebra.de_de_self p.toDual q.toDual)
  th_th_th p q t := DualProjAlg.ext (ProjectionAlgebra.de_de_de p.toDual q.toDual t.toDual)
  de_th p t := DualProjAlg.ext (ProjectionAlgebra.th_de p.toDual t.toDual)
  th_th_de p q t := DualProjAlg.ext (ProjectionAlgebra.de_de_th p.toDual q.toDual t.toDual)
  de_self p := DualProjAlg.ext (ProjectionAlgebra.th_self p.toDual)
  de_de_self p q := DualProjAlg.ext (ProjectionAlgebra.th_th_self p.toDual q.toDual)
  de_de_de p q t := DualProjAlg.ext (ProjectionAlgebra.th_th_th p.toDual q.toDual t.toDual)
  th_de p t := DualProjAlg.ext (ProjectionAlgebra.de_th p.toDual t.toDual)
  de_de_th p q t := DualProjAlg.ext (ProjectionAlgebra.th_th_de p.toDual q.toDual t.toDual)

@[simp] lemma th_ofDual {P : Type u} [ProjectionAlgebra P] (p q : P) :
    th (ofDual p) (ofDual q) = ofDual (de p q) := rfl
@[simp] lemma de_ofDual {P : Type u} [ProjectionAlgebra P] (p q : P) :
    de (ofDual p) (ofDual q) = ofDual (th p q) := rfl
@[simp] lemma th_toDual {P : Type u} [ProjectionAlgebra P] (p q : DualProjAlg P) :
    (th p q).toDual = de p.toDual q.toDual := rfl
@[simp] lemma de_toDual {P : Type u} [ProjectionAlgebra P] (p q : DualProjAlg P) :
    (de p q).toDual = th p.toDual q.toDual := rfl
end DualProjAlg

/-! ### 2. Jones' binary formulation (`rem:unary`) and `drcProjAlg` (`defn:PS`) -/

section JonesBinary
variable {P : Type u} [ProjectionAlgebra P]
/-- Jones' binary left-projection operation `p × q = q δ_p` on a projection algebra. -/
def paMul (p q : P) : P := de p q
/-- Definitional unfolding of `paMul`. -/
lemma paMul_def (p q : P) : paMul p q = de p q := rfl
/-- Jones' binary right-projection operation `p ★ q = p θ_q` on a projection algebra. -/
def paStar (p q : P) : P := th q p
/-- Definitional unfolding of `paStar`. -/
lemma paStar_def (p q : P) : paStar p q = th q p := rfl
/-- Jones' axiom `(LP1)`: $e \times e = e$. -/
theorem paMul_self (e : P) : paMul e e = e := ProjectionAlgebra.de_self e
/-- Jones' axiom `(LP2)`: $(e \times f) \times e = e \times f$. -/
theorem paMul_paMul_self (e f : P) : paMul (paMul e f) e = paMul e f :=
  ProjectionAlgebra.de_de_self e f
/-- Jones' axiom `(LP3)`: $g \times (f \times e) = (g \times f) \times (f \times e)$. -/
theorem paMul_paMul_right (e f g : P) : paMul g (paMul f e) = paMul (paMul g f) (paMul f e) :=
  (ProjectionAlgebra.de_de_de g f e).symm
/-- Jones' axiom `(RP1)`: $e \star e = e$. -/
theorem paStar_self (e : P) : paStar e e = e := ProjectionAlgebra.th_self e
/-- Jones' axiom `(RP2)`: $e \star (f \star e) = f \star e$. -/
theorem paStar_paStar_self (e f : P) : paStar e (paStar f e) = paStar f e :=
  ProjectionAlgebra.th_th_self e f
/-- Jones' axiom `(RP3)`: $(e \star f) \star g = (e \star f) \star (f \star g)$. -/
theorem paStar_paStar_left (e f g : P) :
    paStar (paStar e f) g = paStar (paStar e f) (paStar f g) :=
  (ProjectionAlgebra.th_th_th g f e).symm
/-- Jones' axiom `(PA1)` (first identity): $(f \times e) \star f = f \times e$. -/
theorem paStar_paMul_self (e f : P) : paStar (paMul f e) f = paMul f e :=
  ProjectionAlgebra.th_de f e
/-- Jones' axiom `(PA1)` (second identity): $f \times (e \star f) = e \star f$. -/
theorem paMul_paStar_self (e f : P) : paMul f (paStar e f) = paStar e f :=
  ProjectionAlgebra.de_th f e
/-- Jones' axiom `(PA2)` (first identity):
$(e \star (f \times g)) \star g = (e \star f) \star g$. -/
theorem paStar_paMul_paStar (e f g : P) :
    paStar (paStar e (paMul f g)) g = paStar (paStar e f) g :=
  ProjectionAlgebra.th_th_de g f e
/-- Jones' axiom `(PA2)` (second identity):
$g \times ((g \star f) \times e) = g \times (f \times e)$. -/
theorem paMul_paStar_paMul (e f g : P) :
    paMul g (paMul (paStar g f) e) = paMul g (paMul f e) :=
  ProjectionAlgebra.de_de_th g f e
end JonesBinary

/-- Converse of Remark 4.2: construct a `ProjectionAlgebra P` from Jones'
binary operations `mul` ($\times$) and `star` ($\star$) satisfying `(LP1)`–`(LP3)`,
`(RP1)`–`(RP3)`, and `(PA1)`–`(PA2)`, via $q\theta_p = q \star p$ and $q\delta_p = p \times q$. -/
@[instance_reducible]
def ProjectionAlgebra.ofJonesBinary {P : Type u} (mul star : P → P → P)
    (hlp1 : ∀ e : P, mul e e = e)
    (hlp2 : ∀ e f : P, mul (mul e f) e = mul e f)
    (hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e))
    (hrp1 : ∀ e : P, star e e = e)
    (hrp2 : ∀ e f : P, star e (star f e) = star f e)
    (hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g))
    (hpa1l : ∀ e f : P, star (mul f e) f = mul f e)
    (hpa1r : ∀ e f : P, mul f (star e f) = star e f)
    (hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g)
    (hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)) :
    ProjectionAlgebra P where
  th p q := star q p
  de p q := mul p q
  th_self p := hrp1 p
  th_th_self p q := hrp2 p q
  th_th_th p q t := (hrp3 t q p).symm
  de_th p t := hpa1r t p
  th_th_de p q t := hpa2l t q p
  de_self p := hlp1 p
  de_de_self p q := hlp2 p q
  de_de_de p q t := (hlp3 t q p).symm
  th_de p t := hpa1l t p
  de_de_th p q t := hpa2r t q p

/-- Right projection action `th` of `ProjectionAlgebra.ofJonesBinary`. -/
lemma ProjectionAlgebra.ofJonesBinary_th {P : Type u} {mul star : P → P → P}
    {hlp1 : ∀ e : P, mul e e = e}
    {hlp2 : ∀ e f : P, mul (mul e f) e = mul e f}
    {hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e)}
    {hrp1 : ∀ e : P, star e e = e}
    {hrp2 : ∀ e f : P, star e (star f e) = star f e}
    {hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g)}
    {hpa1l : ∀ e f : P, star (mul f e) f = mul f e}
    {hpa1r : ∀ e f : P, mul f (star e f) = star e f}
    {hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g}
    {hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)} (p q : P) :
    (ProjectionAlgebra.ofJonesBinary mul star hlp1 hlp2 hlp3 hrp1 hrp2 hrp3
      hpa1l hpa1r hpa2l hpa2r).th p q = star q p := rfl

/-- Left projection action `de` of `ProjectionAlgebra.ofJonesBinary`. -/
lemma ProjectionAlgebra.ofJonesBinary_de {P : Type u} {mul star : P → P → P}
    {hlp1 : ∀ e : P, mul e e = e}
    {hlp2 : ∀ e f : P, mul (mul e f) e = mul e f}
    {hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e)}
    {hrp1 : ∀ e : P, star e e = e}
    {hrp2 : ∀ e f : P, star e (star f e) = star f e}
    {hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g)}
    {hpa1l : ∀ e f : P, star (mul f e) f = mul f e}
    {hpa1r : ∀ e f : P, mul f (star e f) = star e f}
    {hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g}
    {hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)} (p q : P) :
    (ProjectionAlgebra.ofJonesBinary mul star hlp1 hlp2 hlp3 hrp1 hrp2 hrp3
      hpa1l hpa1r hpa2l hpa2r).de p q = mul p q := rfl

/-- Round-trip identity recovering `mul` ($\times$) from `ProjectionAlgebra.ofJonesBinary`. -/
theorem paMul_ofJonesBinary {P : Type u} (mul star : P → P → P)
    (hlp1 : ∀ e : P, mul e e = e)
    (hlp2 : ∀ e f : P, mul (mul e f) e = mul e f)
    (hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e))
    (hrp1 : ∀ e : P, star e e = e)
    (hrp2 : ∀ e f : P, star e (star f e) = star f e)
    (hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g))
    (hpa1l : ∀ e f : P, star (mul f e) f = mul f e)
    (hpa1r : ∀ e f : P, mul f (star e f) = star e f)
    (hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g)
    (hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)) :
    @paMul P (ProjectionAlgebra.ofJonesBinary mul star hlp1 hlp2 hlp3 hrp1 hrp2 hrp3
      hpa1l hpa1r hpa2l hpa2r) = mul := rfl

/-- Round-trip identity recovering `star` ($\star$) from `ProjectionAlgebra.ofJonesBinary`. -/
theorem paStar_ofJonesBinary {P : Type u} (mul star : P → P → P)
    (hlp1 : ∀ e : P, mul e e = e)
    (hlp2 : ∀ e f : P, mul (mul e f) e = mul e f)
    (hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e))
    (hrp1 : ∀ e : P, star e e = e)
    (hrp2 : ∀ e f : P, star e (star f e) = star f e)
    (hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g))
    (hpa1l : ∀ e f : P, star (mul f e) f = mul f e)
    (hpa1r : ∀ e f : P, mul f (star e f) = star e f)
    (hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g)
    (hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)) :
    @paStar P (ProjectionAlgebra.ofJonesBinary mul star hlp1 hlp2 hlp3 hrp1 hrp2 hrp3
      hpa1l hpa1r hpa2l hpa2r) = star := rfl

/-- Round-trip identity showing `ProjectionAlgebra.ofJonesBinary` applied to `(paMul, paStar)`
recovers the original `ProjectionAlgebra` structure. -/
@[simp] theorem ProjectionAlgebra.ofJonesBinary_paMul_paStar {P : Type u}
    [inst : ProjectionAlgebra P] :
    ProjectionAlgebra.ofJonesBinary (@paMul P inst) (@paStar P inst)
      paMul_self paMul_paMul_self paMul_paMul_right
      paStar_self paStar_paStar_self paStar_paStar_left
      paStar_paMul_self paMul_paStar_self paStar_paMul_paStar paMul_paStar_paMul = inst :=
  ProjectionAlgebra.ext (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Jones' full 12-axiom binary projection-algebra specification (`(LP1)`–`(LP4)`, `(RP1)`–`(RP4)`,
`(PA1)`–`(PA2)`) from Remark 4.2. -/
def IsJonesBinaryProjAlg {P : Type u} (mul star : P → P → P) : Prop :=
  (∀ e : P, mul e e = e) ∧
  (∀ e f : P, mul (mul e f) e = mul e f) ∧
  (∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e)) ∧
  (∀ e f g : P, mul (mul g f) e = mul (mul g f) (mul g e)) ∧
  (∀ e : P, star e e = e) ∧
  (∀ e f : P, star e (star f e) = star f e) ∧
  (∀ e f g : P, star (star e f) g = star (star e f) (star f g)) ∧
  (∀ e f g : P, star e (star f g) = star (star e g) (star f g)) ∧
  (∀ e f : P, star (mul f e) f = mul f e) ∧
  (∀ e f : P, mul f (star e f) = star e f) ∧
  (∀ e f g : P, star (star e (mul f g)) g = star (star e f) g) ∧
  (∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e))

/-- Definitional unfolding of `IsJonesBinaryProjAlg`. -/
lemma isJonesBinaryProjAlg_def {P : Type u} (mul star : P → P → P) :
    IsJonesBinaryProjAlg mul star ↔
      (∀ e : P, mul e e = e) ∧
      (∀ e f : P, mul (mul e f) e = mul e f) ∧
      (∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e)) ∧
      (∀ e f g : P, mul (mul g f) e = mul (mul g f) (mul g e)) ∧
      (∀ e : P, star e e = e) ∧
      (∀ e f : P, star e (star f e) = star f e) ∧
      (∀ e f g : P, star (star e f) g = star (star e f) (star f g)) ∧
      (∀ e f g : P, star e (star f g) = star (star e g) (star f g)) ∧
      (∀ e f : P, star (mul f e) f = mul f e) ∧
      (∀ e f : P, mul f (star e f) = star e f) ∧
      (∀ e f g : P, star (star e (mul f g)) g = star (star e f) g) ∧
      (∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)) := Iff.rfl

/-- The projection algebra $\mathbf{P}(S)$ on the projections `Proj S` of a DRC-semigroup `S`
(`defn:PS`), registered as `@[instance_reducible] def` rather than a global `instance`. -/
@[instance_reducible]
def drcProjAlg (S : Type u) [DRCSemigroup S] : ProjectionAlgebra (Proj S) where
  th := drcTheta; de := drcDelta
  th_self := drcTheta_self; th_th_self := drcTheta_drcTheta_self
  th_th_th := drcTheta_drcTheta_drcTheta; de_th := drcDelta_drcTheta
  th_th_de := drcTheta_drcTheta_drcDelta
  de_self := drcDelta_self; de_de_self := drcDelta_drcDelta_self
  de_de_de := drcDelta_drcDelta_drcDelta; th_de := drcTheta_drcDelta
  de_de_th := drcDelta_drcDelta_drcTheta

@[simp, grind =] lemma drcProjAlg_th {S : Type u} [DRCSemigroup S] (p q : Proj S) :
    @ProjectionAlgebra.th (Proj S) (drcProjAlg S) p q = drcTheta p q := rfl
@[simp, grind =] lemma drcProjAlg_de {S : Type u} [DRCSemigroup S] (p q : Proj S) :
    @ProjectionAlgebra.de (Proj S) (drcProjAlg S) p q = drcDelta p q := rfl

/-! ### 3. Derived laws `lem:leqleqF` and `(P6)`–`(P10)` (`lem:P`) -/

section DerivedLaws
variable {P : Type u} [ProjectionAlgebra P]

/-- Symmetry implication (`lem:leqleqF`): $p = p\theta_q \implies p = q\theta_p$. -/
theorem eq_th_of_self_eq_th {p q : P} (h : p = th q p) : p = th p q :=
  calc p = th p p := (ProjectionAlgebra.th_self p).symm
    _ = th p (th q p) := by rw [← h]
    _ = th (th p q) (th q p) := (ProjectionAlgebra.th_th_th p q p).symm
    _ = th (th p q) p := by rw [← h]
    _ = th p q := ProjectionAlgebra.th_th_self p q

/-- Dual symmetry implication (`lem:leqleqF`): $p = p\delta_q \implies p = q\delta_p$. -/
theorem eq_de_of_self_eq_de {p q : P} (h : p = de q p) : p = de p q :=
  congrArg DualProjAlg.toDual (eq_th_of_self_eq_th (congrArg DualProjAlg.ofDual h))

/-- `(P6)`: $t\theta_p\theta_p = t\theta_p$. -/
@[simp, grind =] theorem th_th (p t : P) : th p (th p t) = th p t := by
  rw [← ProjectionAlgebra.de_th p t, ProjectionAlgebra.th_de]
/-- Composition form of `(P6)`: $\theta_p\theta_p = \theta_p$. -/
theorem th_comp_th (p : P) : th p ∘ th p = th p := funext (th_th p)
/-- `(P7)` first identity (pointwise): $t\theta_{q\theta_p}\theta_p = t\theta_{q\theta_p}$. -/
theorem th_th_apply_left (p q t : P) : th p (th (th p q) t) = th (th p q) t := by
  rw [← ProjectionAlgebra.th_th_th p (th p q) t, th_th p q, th_th]
/-- `(P7)` first identity (composition): $\theta_{q\theta_p} = \theta_{q\theta_p}\theta_p$. -/
theorem th_th_eq_comp_left (p q : P) : th (th p q) = th p ∘ th (th p q) :=
  funext fun t ↦ (th_th_apply_left p q t).symm
/-- `(P7)` second identity (pointwise): $t\theta_p\theta_{q\theta_p} = t\theta_{q\theta_p}$. -/
theorem th_th_apply_right (p q t : P) : th (th p q) (th p t) = th (th p q) t := by
  rw [← ProjectionAlgebra.th_th_de (th p q) p t, ProjectionAlgebra.de_th, th_th]
/-- `(P7)` second identity (composition): $\theta_{q\theta_p} = \theta_p\theta_{q\theta_p}$. -/
theorem th_th_eq_comp_right (p q : P) : th (th p q) = th (th p q) ∘ th p :=
  funext fun t ↦ (th_th_apply_right p q t).symm
/-- `(P8)`: $q\theta_{q\theta_p} = q\theta_p$. -/
@[simp, grind =] theorem th_right_th (p q : P) : th (th p q) q = th p q := by
  conv_lhs => arg 2; rw [← ProjectionAlgebra.th_self q]
  rw [ProjectionAlgebra.th_th_th, ProjectionAlgebra.th_self]
/-- `(P9)`: $p\delta_q\theta_p = q\theta_p$. -/
@[simp, grind =] theorem th_de_th (p q : P) : th p (de q p) = th p q := by
  have h : de q p = th (de q p) q := eq_th_of_self_eq_th (ProjectionAlgebra.th_de q p).symm
  rw [h, ProjectionAlgebra.th_th_de, ProjectionAlgebra.th_self]
/-- `(P10)` (pointwise): $t\delta_q\theta_{q\theta_p} = t\delta_q\theta_p$. -/
theorem de_th_th (p q t : P) : th (th p q) (de q t) = th p (de q t) := by
  rw [← ProjectionAlgebra.th_de q t, ProjectionAlgebra.th_th_th]
/-- `(P10)` (composition): $\delta_q\theta_{q\theta_p} = \delta_q\theta_p$. -/
theorem de_th_th_comp (p q : P) : th (th p q) ∘ de q = th p ∘ de q := funext (de_th_th p q)
/-- Dual `(P6)`: $t\delta_p\delta_p = t\delta_p$. -/
@[simp, grind =] theorem de_de (p t : P) : de p (de p t) = de p t :=
  congrArg DualProjAlg.toDual (th_th (DualProjAlg.ofDual p) (DualProjAlg.ofDual t))
/-- Dual composition form of `(P6)`: $\delta_p\delta_p = \delta_p$. -/
theorem de_comp_de (p : P) : de p ∘ de p = de p := funext (de_de p)
/-- Dual `(P7)` first identity (pointwise): $t\delta_{q\delta_p}\delta_p = t\delta_{q\delta_p}$. -/
theorem de_de_apply_left (p q t : P) : de p (de (de p q) t) = de (de p q) t :=
  congrArg DualProjAlg.toDual
    (th_th_apply_left (DualProjAlg.ofDual p) (DualProjAlg.ofDual q) (DualProjAlg.ofDual t))
/-- Dual `(P7)` first identity (composition): $\delta_{q\delta_p} = \delta_{q\delta_p}\delta_p$. -/
theorem de_de_eq_comp_left (p q : P) : de (de p q) = de p ∘ de (de p q) :=
  funext fun t ↦ (de_de_apply_left p q t).symm
/-- Dual `(P7)` second identity (pointwise): $t\delta_p\delta_{q\delta_p} = t\delta_{q\delta_p}$. -/
theorem de_de_apply_right (p q t : P) : de (de p q) (de p t) = de (de p q) t :=
  congrArg DualProjAlg.toDual
    (th_th_apply_right (DualProjAlg.ofDual p) (DualProjAlg.ofDual q) (DualProjAlg.ofDual t))
/-- Dual `(P7)` second identity (composition): $\delta_{q\delta_p} = \delta_p\delta_{q\delta_p}$. -/
theorem de_de_eq_comp_right (p q : P) : de (de p q) = de (de p q) ∘ de p :=
  funext fun t ↦ (de_de_apply_right p q t).symm
/-- Dual `(P8)`: $q\delta_{q\delta_p} = q\delta_p$. -/
@[simp, grind =] theorem de_right_de (p q : P) : de (de p q) q = de p q :=
  congrArg DualProjAlg.toDual (th_right_th (DualProjAlg.ofDual p) (DualProjAlg.ofDual q))
/-- Dual `(P9)`: $p\theta_q\delta_p = q\delta_p$. -/
@[simp, grind =] theorem de_th_de (p q : P) : de p (th q p) = de p q :=
  congrArg DualProjAlg.toDual (th_de_th (DualProjAlg.ofDual p) (DualProjAlg.ofDual q))
/-- Dual `(P10)` (pointwise): $t\theta_q\delta_{q\delta_p} = t\theta_q\delta_p$. -/
theorem th_de_de (p q t : P) : de (de p q) (th q t) = de p (th q t) :=
  congrArg DualProjAlg.toDual
    (de_th_th (DualProjAlg.ofDual p) (DualProjAlg.ofDual q) (DualProjAlg.ofDual t))
/-- Dual `(P10)` (composition): $\theta_q\delta_{q\delta_p} = \theta_q\delta_p$. -/
theorem th_de_de_comp (p q : P) : de (de p q) ∘ th q = de p ∘ th q := funext (th_de_de p q)
/-- Jones' axiom `(LP4)` (`rem:unary`, `rem:P7`):
$(g \times f) \times e = (g \times f) \times (g \times e)$. -/
theorem paMul_paMul_left (e f g : P) : paMul (paMul g f) e = paMul (paMul g f) (paMul g e) :=
  congrFun (de_de_eq_comp_right g f) e
/-- Jones' axiom `(RP4)` (`rem:unary`, `rem:P7`):
$e \star (f \star g) = (e \star g) \star (f \star g)$. -/
theorem paStar_paStar_right (e f g : P) :
    paStar e (paStar f g) = paStar (paStar e g) (paStar f g) :=
  congrFun (th_th_eq_comp_right g f) e
end DerivedLaws

/-- Every `ProjectionAlgebra` satisfies all 12 of Jones' binary axioms `(LP1)`–`(LP4)`,
`(RP1)`–`(RP4)`, and `(PA1)`–`(PA2)` under `paMul` and `paStar`. -/
theorem isJonesBinaryProjAlg_paMul_paStar (P : Type u) [ProjectionAlgebra P] :
    IsJonesBinaryProjAlg (@paMul P _) (@paStar P _) :=
  ⟨paMul_self, paMul_paMul_self, paMul_paMul_right, paMul_paMul_left,
   paStar_self, paStar_paStar_self, paStar_paStar_left, paStar_paStar_right,
   paStar_paMul_self, paMul_paStar_self, paStar_paMul_paStar, paMul_paStar_paMul⟩

/-- Redundancy of Jones' axiom `(LP4)`: `(LP4)` is a
consequence of `(LP1)`–`(LP3)`, `(RP1)`–`(RP3)`, and `(PA1)`–`(PA2)`. -/
theorem jones_lp4_of_axioms {P : Type u} (mul star : P → P → P)
    (hlp1 : ∀ e : P, mul e e = e)
    (hlp2 : ∀ e f : P, mul (mul e f) e = mul e f)
    (hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e))
    (hrp1 : ∀ e : P, star e e = e)
    (hrp2 : ∀ e f : P, star e (star f e) = star f e)
    (hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g))
    (hpa1l : ∀ e f : P, star (mul f e) f = mul f e)
    (hpa1r : ∀ e f : P, mul f (star e f) = star e f)
    (hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g)
    (hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)) (e f g : P) :
    mul (mul g f) e = mul (mul g f) (mul g e) :=
  @paMul_paMul_left P
    (ProjectionAlgebra.ofJonesBinary mul star hlp1 hlp2 hlp3 hrp1 hrp2 hrp3 hpa1l hpa1r hpa2l hpa2r)
    e f g

/-- Redundancy of Jones' axiom `(RP4)`: `(RP4)` is a
consequence of `(LP1)`–`(LP3)`, `(RP1)`–`(RP3)`, and `(PA1)`–`(PA2)`. -/
theorem jones_rp4_of_axioms {P : Type u} (mul star : P → P → P)
    (hlp1 : ∀ e : P, mul e e = e)
    (hlp2 : ∀ e f : P, mul (mul e f) e = mul e f)
    (hlp3 : ∀ e f g : P, mul g (mul f e) = mul (mul g f) (mul f e))
    (hrp1 : ∀ e : P, star e e = e)
    (hrp2 : ∀ e f : P, star e (star f e) = star f e)
    (hrp3 : ∀ e f g : P, star (star e f) g = star (star e f) (star f g))
    (hpa1l : ∀ e f : P, star (mul f e) f = mul f e)
    (hpa1r : ∀ e f : P, mul f (star e f) = star e f)
    (hpa2l : ∀ e f g : P, star (star e (mul f g)) g = star (star e f) g)
    (hpa2r : ∀ e f g : P, mul g (mul (star g f) e) = mul g (mul f e)) (e f g : P) :
    star e (star f g) = star (star e g) (star f g) :=
  @paStar_paStar_right P
    (ProjectionAlgebra.ofJonesBinary mul star hlp1 hlp2 hlp3 hrp1 hrp2 hrp3 hpa1l hpa1r hpa2l hpa2r)
    e f g

/-- Equivalence between Jones' binary projection-algebra axioms (`(LP1)`–`(LP4)`, `(RP1)`–`(RP4)`,
`(PA1)`–`(PA2)`) and the unary `ProjectionAlgebra` axiomatization (`(P1)`–`(P5)`, Remark 4.2
`\label{rem:unary}`). -/
theorem isJonesBinaryProjAlg_iff_exists_projectionAlgebra {P : Type u} (mul star : P → P → P) :
    IsJonesBinaryProjAlg mul star ↔
      ∃ inst : ProjectionAlgebra P, @paMul P inst = mul ∧ @paStar P inst = star := by
  constructor
  · rintro ⟨hlp1, hlp2, hlp3, _, hrp1, hrp2, hrp3, _, hpa1l, hpa1r, hpa2l, hpa2r⟩
    exact ⟨ProjectionAlgebra.ofJonesBinary mul star
      hlp1 hlp2 hlp3 hrp1 hrp2 hrp3 hpa1l hpa1r hpa2l hpa2r, rfl, rfl⟩
  · rintro ⟨inst, rfl, rfl⟩
    exact @isJonesBinaryProjAlg_paMul_paStar P inst

/-! ### 4. Natural partial order `paLE` (`lem:leqP`, `lem:thpthq`) -/

section NaturalOrder
variable {P : Type u} [ProjectionAlgebra P]

/-- The natural partial order on a projection algebra `P`: `paLE p q` holds iff `p = th q p`. -/
def paLE (p q : P) : Prop := p = th q p
/-- Definitional unfolding of `paLE`. -/
lemma paLE_def (p q : P) : paLE p q = (p = th q p) := rfl
/-- Simp characterization of `paLE`. -/
@[simp, grind =] theorem paLE_iff {p q : P} : paLE p q ↔ p = th q p := Iff.rfl

private lemma leqP_two_imp_one {p q : P} (h : p ∈ Set.range (th q)) : p = th q p := by
  rcases h with ⟨r, rfl⟩; exact (th_th q r).symm

private lemma leqP_one_imp_five {p q : P} (h : p = th q p) :
    p = th q p ∧ p = de q p ∧ p = th p q ∧ p = de p q := by
  have hde : p = de q p := by
    calc p = th q p := h
      _ = de q (th q p) := (ProjectionAlgebra.de_th q p).symm
      _ = de q p := by rw [← h]
  exact ⟨h, hde, eq_th_of_self_eq_th h, eq_de_of_self_eq_de hde⟩

private lemma leqP_four_imp_three {p q : P} (h : p ∈ Set.range (de q)) : p = de q p := by
  rcases h with ⟨r, hr⟩
  exact congrArg DualProjAlg.toDual
    (leqP_two_imp_one (P := DualProjAlg P) ⟨DualProjAlg.ofDual r, congrArg DualProjAlg.ofDual hr⟩)

private lemma leqP_three_imp_five {p q : P} (h : p = de q p) :
    p = th q p ∧ p = de q p ∧ p = th p q ∧ p = de p q := by
  have hd := leqP_one_imp_five (P := DualProjAlg P) (congrArg DualProjAlg.ofDual h)
  exact ⟨congrArg DualProjAlg.toDual hd.2.1, congrArg DualProjAlg.toDual hd.1,
    congrArg DualProjAlg.toDual hd.2.2.2, congrArg DualProjAlg.toDual hd.2.2.1⟩

/-- Five-way equivalence for the natural partial order on a projection algebra (`lem:leqP`). -/
theorem paLE_tfae (p q : P) :
    List.TFAE [p = th q p, p ∈ Set.range (th q), p = de q p, p ∈ Set.range (de q),
      p = th q p ∧ p = de q p ∧ p = th p q ∧ p = de p q] := by
  refine List.tfae_of_forall (b := p = th q p) fun x hx ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨leqP_two_imp_one, fun h ↦ ⟨p, h.symm⟩⟩
  · exact ⟨fun h ↦ (leqP_three_imp_five h).1, fun h ↦ (leqP_one_imp_five h).2.1⟩
  · exact ⟨fun h ↦ (leqP_three_imp_five (leqP_four_imp_three h)).1,
      fun h ↦ ⟨p, (leqP_one_imp_five h).2.1.symm⟩⟩
  · exact ⟨fun h ↦ h.1, leqP_one_imp_five⟩

theorem paLE_iff_mem_range_th {p q : P} : paLE p q ↔ p ∈ Set.range (th q) :=
  (paLE_tfae p q).out 1 2
theorem paLE_iff_eq_de {p q : P} : paLE p q ↔ p = de q p := (paLE_tfae p q).out 1 3
theorem paLE_iff_mem_range_de {p q : P} : paLE p q ↔ p ∈ Set.range (de q) :=
  (paLE_tfae p q).out 1 4
theorem paLE_iff_all {p q : P} :
    paLE p q ↔ p = th q p ∧ p = de q p ∧ p = th p q ∧ p = de p q :=
  (paLE_tfae p q).out 1 5

/-- Extract `p = th q p` from `paLE p q`. -/
lemma paLE_eq_th {p q : P} (h : paLE p q) : p = th q p := h
/-- Extract `p = de q p` from `paLE p q`. -/
lemma paLE_eq_de {p q : P} (h : paLE p q) : p = de q p := paLE_iff_eq_de.mp h
/-- Extract `p = th p q` from `paLE p q`. -/
lemma paLE_eq_th_symm {p q : P} (h : paLE p q) : p = th p q := (paLE_iff_all.mp h).2.2.1
/-- Extract `p = de p q` from `paLE p q`. -/
lemma paLE_eq_de_symm {p q : P} (h : paLE p q) : p = de p q := (paLE_iff_all.mp h).2.2.2

/-- Every element in the range of `th q` lies below `q` in `paLE`. -/
theorem th_paLE (q p : P) : paLE (th q p) q := paLE_iff_mem_range_th.mpr ⟨p, rfl⟩
/-- Every element in the range of `de q` lies below `q` in `paLE`. -/
theorem de_paLE (q p : P) : paLE (de q p) q := paLE_iff_mem_range_de.mpr ⟨p, rfl⟩

theorem paLE_ofDual_iff {p q : P} :
    paLE (DualProjAlg.ofDual p) (DualProjAlg.ofDual q) ↔ paLE p q := by
  rw [paLE_iff, DualProjAlg.th_ofDual]
  exact ⟨fun h ↦ paLE_iff_eq_de.mpr (congrArg DualProjAlg.toDual h),
    fun h ↦ congrArg DualProjAlg.ofDual (paLE_eq_de h)⟩

/-- Reflexivity of `paLE`. -/
theorem paLE_refl (p : P) : paLE p p := (ProjectionAlgebra.th_self p).symm
/-- Antisymmetry of `paLE`. -/
theorem paLE_antisymm {p q : P} (hpq : paLE p q) (hqp : paLE q p) : p = q :=
  calc p = th q p := hpq
    _ = th (th p q) p := by rw [← hqp]
    _ = th p q := ProjectionAlgebra.th_th_self p q
    _ = q := hqp.symm
/-- Transitivity of `paLE`. -/
theorem paLE_trans {p q r : P} (hpq : paLE p q) (hqr : paLE q r) : paLE p r :=
  calc p = th q p := hpq
    _ = th q (th q p) := (th_th q p).symm
    _ = th (th r q) (th q p) := by rw [← hqr]
    _ = th r (th q p) := ProjectionAlgebra.th_th_th r q p
    _ = th r p := by rw [← hpq]

/-- The image of `th p` equals the principal down-set `{q | paLE q p}`. -/
theorem range_th_eq_ic (p : P) : Set.range (th p) = {q : P | paLE q p} :=
  Set.ext fun _ ↦ paLE_iff_mem_range_th.symm
/-- The image of `de p` equals the principal down-set `{q | paLE q p}`. -/
theorem range_de_eq_ic (p : P) : Set.range (de p) = {q : P | paLE q p} :=
  Set.ext fun _ ↦ paLE_iff_mem_range_de.symm

/-- Composition absorption for `th` under `paLE` (`lem:thpthq`). -/
theorem paLE_imp_th_comp {p q : P} (h : paLE p q) : th p = th q ∘ th p ∧ th p = th p ∘ th q :=
  ⟨by calc th p = th (th q p) := by rw [← h]
    _ = th q ∘ th (th q p) := th_th_eq_comp_left q p
    _ = th q ∘ th p := by rw [← h],
   by calc th p = th (th q p) := by rw [← h]
    _ = th (th q p) ∘ th q := th_th_eq_comp_right q p
    _ = th p ∘ th q := by rw [← h]⟩

/-- Composition absorption for `de` under `paLE` (`lem:thpthq`). -/
theorem paLE_imp_de_comp {p q : P} (h : paLE p q) : de p = de q ∘ de p ∧ de p = de p ∘ de q := by
  have hd : p = de q p := paLE_eq_de h
  exact ⟨by calc de p = de (de q p) := by rw [← hd]
      _ = de q ∘ de (de q p) := de_de_eq_comp_left q p
      _ = de q ∘ de p := by rw [← hd],
    by calc de p = de (de q p) := by rw [← hd]
      _ = de (de q p) ∘ de q := de_de_eq_comp_right q p
      _ = de p ∘ de q := by rw [← hd]⟩

/-- Pointwise left absorption `th q (th p t) = th p t` when `paLE p q`. -/
lemma paLE_imp_th_th_left {p q : P} (h : paLE p q) (t : P) : th q (th p t) = th p t :=
  (congrFun (paLE_imp_th_comp h).1 t).symm
/-- Pointwise right absorption `th p (th q t) = th p t` when `paLE p q`. -/
lemma paLE_imp_th_th_right {p q : P} (h : paLE p q) (t : P) : th p (th q t) = th p t :=
  (congrFun (paLE_imp_th_comp h).2 t).symm
/-- Pointwise left absorption `de q (de p t) = de p t` when `paLE p q`. -/
lemma paLE_imp_de_de_left {p q : P} (h : paLE p q) (t : P) : de q (de p t) = de p t :=
  (congrFun (paLE_imp_de_comp h).1 t).symm
/-- Pointwise right absorption `de p (de q t) = de p t` when `paLE p q`. -/
lemma paLE_imp_de_de_right {p q : P} (h : paLE p q) (t : P) : de p (de q t) = de p t :=
  (congrFun (paLE_imp_de_comp h).2 t).symm
end NaturalOrder

/-- Natural partial order on a projection algebra `P` induced by `paLE`.
Registered as `@[instance_reducible] def` (not a global `instance`) to prevent typeclass diamonds
with `instPartialOrderObj`. -/
@[instance_reducible]
def paPartialOrder (P : Type u) [ProjectionAlgebra P] : PartialOrder P where
  le := paLE; le_refl := paLE_refl; le_trans _ _ _ := paLE_trans; le_antisymm _ _ := paLE_antisymm

/-- Characterization of `≤` in `paPartialOrder` via `paLE`. -/
lemma paPartialOrder_le_iff {P : Type u} [ProjectionAlgebra P] {p q : P} :
    @LE.le P (paPartialOrder P).toLE p q ↔ paLE p q := Iff.rfl

/-- The natural order `paLE` on `drcProjAlg S` agrees with `projLE`. -/
@[grind =] theorem drcProjAlg_paLE_iff {S : Type u} [DRCSemigroup S] (p q : Proj S) :
    @paLE (Proj S) (drcProjAlg S) p q ↔ projLE p.1 q.1 := by
  let _ := drcProjAlg S
  constructor
  · intro hpq
    have hpq' : p.1 = (drcTheta q p).1 :=
      congrArg Subtype.val (by simpa [paLE_iff, drcProjAlg_th] using hpq)
    have hmul : p.1 = q.1 * p.1 := by
      calc p.1 = (drcTheta q p).1 := hpq'
        _ = DRCSemigroup.r (p.1 * q.1) := drcTheta_val q p
        _ = q.1 * DRCSemigroup.r (p.1 * q.1) := (r_mul_proj q.2 p.1).1
        _ = q.1 * p.1 := by rw [← drcTheta_val q p, ← hpq']
    exact (projLE_iff_mul_right p.2 q.2).mpr hmul
  · intro hpq
    have hmul := (projLE_iff_mul_left p.2 q.2).mp hpq
    exact Proj.ext (by rw [drcProjAlg_th, drcTheta_val, ← hmul, Proj.r_eq])

/-! ### 5. The relation `projF`, chains, `lem:pkql`, `cor:thp=thq`, and `lem:Dpp` -/

section ProjFAndChains
variable {P : Type u} [ProjectionAlgebra P]

/-- The fundamental relation `projF p q` ($p \mathrel{\mathcal{F}} q$) on a projection algebra:
$p = q\delta_p$ and $q = p\theta_q$. -/
def projF (p q : P) : Prop := p = de p q ∧ q = th q p
/-- Definitional unfolding of `projF`. -/
lemma projF_def (p q : P) : projF p q = (p = de p q ∧ q = th q p) := rfl
/-- Simp characterization of `projF`. -/
@[simp, grind =] theorem projF_iff {p q : P} : projF p q ↔ p = de p q ∧ q = th q p := Iff.rfl
/-- Reflexivity of `projF`. -/
theorem projF_refl (p : P) : projF p p :=
  ⟨(ProjectionAlgebra.de_self p).symm, (ProjectionAlgebra.th_self p).symm⟩

/-- Passing to `DualProjAlg P` reverses `projF`:
$q \mathrel{\mathcal{F}}^{\mathrm{op}} p \iff p \mathrel{\mathcal{F}} q$. -/
theorem projF_ofDual_iff {p q : P} :
    projF (DualProjAlg.ofDual q) (DualProjAlg.ofDual p) ↔ projF p q := by
  simp only [projF_iff, DualProjAlg.de_ofDual, DualProjAlg.th_ofDual]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg DualProjAlg.toDual h2, congrArg DualProjAlg.toDual h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg DualProjAlg.ofDual h2, congrArg DualProjAlg.ofDual h1⟩⟩

/-- First part of `lem:p'q'`: putting $p' = q\delta_p$ and $q' = p\theta_q$,
we have $p' \mathrel{\mathcal{F}} q'$. -/
theorem projF_de_th (p q : P) : projF (de p q) (th q p) := by
  have h1 : de p q = de (de p q) (th q p) :=
    calc de p q = de p (th q p) := (de_th_de p q).symm
      _ = de (de p q) (th q p) := (th_de_de p q p).symm
  have h2 : th q p = th (th q p) (de p q) := by
    have hd : de (DualProjAlg.ofDual q) (DualProjAlg.ofDual p) =
        de (de (DualProjAlg.ofDual q) (DualProjAlg.ofDual p))
          (th (DualProjAlg.ofDual p) (DualProjAlg.ofDual q)) :=
      calc de (DualProjAlg.ofDual q) (DualProjAlg.ofDual p)
          = de (DualProjAlg.ofDual q) (th (DualProjAlg.ofDual p) (DualProjAlg.ofDual q)) :=
            (de_th_de (DualProjAlg.ofDual q) (DualProjAlg.ofDual p)).symm
        _ = de (de (DualProjAlg.ofDual q) (DualProjAlg.ofDual p))
              (th (DualProjAlg.ofDual p) (DualProjAlg.ofDual q)) :=
            (th_de_de (DualProjAlg.ofDual q) (DualProjAlg.ofDual p) (DualProjAlg.ofDual q)).symm
    exact congrArg DualProjAlg.toDual hd
  exact ⟨h1, h2⟩

/-- Second part of `lem:p'q'` (`th`): $\theta_p\theta_q = \theta_{q\delta_p}\theta_{p\theta_q}$. -/
theorem th_comp_eq_th_de_th (p q : P) : th q ∘ th p = th (th q p) ∘ th (de p q) := by
  funext t
  calc th q (th p t) = th (th q p) (th p t) := (ProjectionAlgebra.th_th_th q p t).symm
    _ = th (th q p) (th (de p (th q p)) t) := (ProjectionAlgebra.th_th_de (th q p) p t).symm
    _ = th (th q p) (th (de p q) t) := by rw [de_th_de]

/-- Second part of `lem:p'q'` (`de`): $\delta_q\delta_p = \delta_{p\theta_q}\delta_{q\delta_p}$. -/
theorem de_comp_eq_de_de_th (p q : P) : de p ∘ de q = de (de p q) ∘ de (th q p) := by
  funext t
  exact congrArg DualProjAlg.toDual
    (congrFun (th_comp_eq_th_de_th (DualProjAlg.ofDual q) (DualProjAlg.ofDual p))
      (DualProjAlg.ofDual t))

/-- Third part of `lem:p'q'`: if $p \le r \mathrel{\mathcal{F}} q$, then $q\delta_p = p$. -/
theorem de_eq_self_of_paLE_projF {p q r : P} (hpr : paLE p r) (hrq : projF r q) : de p q = p :=
  calc de p q = de p (de r q) := (paLE_imp_de_de_right hpr q).symm
    _ = de p r := by rw [← hrq.1]
    _ = p := (paLE_eq_de_symm hpr).symm

/-- Fourth part of `lem:p'q'`: if $p \mathrel{\mathcal{F}} s \ge q$, then $p\theta_q = q$. -/
theorem th_eq_self_of_projF_paLE {p q s : P} (hps : projF p s) (hqs : paLE q s) : th q p = q :=
  congrArg DualProjAlg.toDual
    (de_eq_self_of_paLE_projF (paLE_ofDual_iff.mpr hqs) (projF_ofDual_iff.mpr hps))

/-- Combined statement of `lem:p'q'` for `p' = de p q` and `q' = th q p`. -/
theorem projF_reduced_pair (p q : P) :
    (paLE (de p q) p ∧ paLE (th q p) q ∧ projF (de p q) (th q p)) ∧
    (th q ∘ th p = th (th q p) ∘ th (de p q) ∧ de p ∘ de q = de (de p q) ∘ de (th q p)) ∧
    (∀ r : P, paLE p r → projF r q → de p q = p) ∧
    (∀ s : P, projF p s → paLE q s → th q p = q) :=
  ⟨⟨de_paLE p q, th_paLE q p, projF_de_th p q⟩,
   ⟨th_comp_eq_th_de_th p q, de_comp_eq_de_de_th p q⟩,
   fun _ hpr hrq ↦ de_eq_self_of_paLE_projF hpr hrq,
   fun _ hps hqs ↦ th_eq_self_of_projF_paLE hps hqs⟩

/-- First half of `cor:pqrs`: if $p \mathrel{\mathcal{F}} q$ and $r \le p$,
then $r \mathrel{\mathcal{F}} r\theta_q$. -/
theorem projF_th_of_projF_paLE {p q r : P} (hpq : projF p q) (hrp : paLE r p) :
    projF r (th q r) := by
  have h := projF_de_th r q; rwa [de_eq_self_of_paLE_projF hrp hpq] at h

/-- Second half of `cor:pqrs`: if $p \mathrel{\mathcal{F}} q$ and $s \le q$,
then $s\delta_p \mathrel{\mathcal{F}} s$. -/
theorem projF_de_of_projF_paLE {p q s : P} (hpq : projF p q) (hsq : paLE s q) :
    projF (de p s) s := by
  have h := projF_de_th p s; rwa [th_eq_self_of_projF_paLE hpq hsq] at h

/-- `IsProjChain p ps` holds when `p, q₁, …, qₖ` (for `ps = [q₁, …, qₖ]`) forms an
$\mathcal{F}$-chain
$p \mathrel{\mathcal{F}} q_1 \mathrel{\mathcal{F}} \cdots \mathrel{\mathcal{F}} q_k$. -/
def IsProjChain : P → List P → Prop
  | _, [] => True
  | p, q :: qs => projF p q ∧ IsProjChain q qs

@[simp] lemma isProjChain_nil (p : P) : IsProjChain p [] := trivial
@[simp, grind =] lemma isProjChain_cons (p q : P) (qs : List P) :
    IsProjChain p (q :: qs) ↔ projF p q ∧ IsProjChain q qs := Iff.rfl

/-- Last element of the nonempty chain `(p :: ps)`. -/
def chainLast (p : P) (ps : List P) : P := ps.getLastD p
omit [ProjectionAlgebra P] in
@[simp, grind =] lemma chainLast_nil (p : P) : chainLast p [] = p := rfl
omit [ProjectionAlgebra P] in
@[simp, grind =] lemma chainLast_cons (p q : P) (qs : List P) :
    chainLast p (q :: qs) = chainLast q qs := by cases qs <;> rfl
omit [ProjectionAlgebra P] in
/-- Endpoint of a concatenated nonempty chain. -/
lemma chainLast_append {p₁ q₁ : P} (ps qs : List P) (heq : chainLast p₁ ps = q₁) :
    chainLast p₁ (ps ++ qs) = chainLast q₁ qs := by
  induction ps generalizing p₁ with
  | nil => subst heq; rfl
  | cons p₂ ps ih =>
    rw [List.cons_append, chainLast_cons]
    exact ih (by simpa using heq)

/-- Concatenation of matching `projF`-chains. -/
theorem IsProjChain.append {p₁ q₁ : P} {ps qs : List P} (hp : IsProjChain p₁ ps)
    (hq : IsProjChain q₁ qs) (heq : chainLast p₁ ps = q₁) : IsProjChain p₁ (ps ++ qs) := by
  induction ps generalizing p₁ with
  | nil =>
    have hpe : p₁ = q₁ := by simpa using heq
    simpa [hpe] using hq
  | cons p₂ ps ih =>
    exact ⟨hp.1, ih hp.2 (by simpa using heq)⟩

/-- Iterated right-action $\theta_{p_1} \cdots \theta_{p_k}$ along `ps = [p₁, …, pₖ]`, sending
`t` to `t θ_{p₁} ⋯ θ_{pₖ}`. -/
def thChain (ps : List P) (t : P) : P := ps.foldl (fun x p ↦ th p x) t
@[simp, grind =] lemma thChain_nil (t : P) : thChain [] t = t := rfl
@[simp, grind =] lemma thChain_cons (p : P) (ps : List P) (t : P) :
    thChain (p :: ps) t = thChain ps (th p t) := rfl
/-- Composition law for `thChain` over list concatenation. -/
lemma thChain_append (ps qs : List P) (t : P) :
    thChain (ps ++ qs) t = thChain qs (thChain ps t) := List.foldl_append

/-- Iterated left-action $\delta_{p_k} \cdots \delta_{p_1}$ along `ps = [p₁, …, pₖ]`, sending
`t` to `t δ_{pₖ} ⋯ δ_{p₁}`. -/
def deChain (ps : List P) (t : P) : P := ps.foldr de t
@[simp, grind =] lemma deChain_nil (t : P) : deChain [] t = t := rfl
@[simp, grind =] lemma deChain_cons (p : P) (ps : List P) (t : P) :
    deChain (p :: ps) t = de p (deChain ps t) := rfl
/-- Composition law for `deChain` over list concatenation. -/
lemma deChain_append (ps qs : List P) (t : P) :
    deChain (ps ++ qs) t = deChain ps (deChain qs t) := List.foldr_append

/-- Iterated `de` endpoint $p_k \delta_{p_{k-1}} \cdots \delta_{p_1}$ of a nonempty list
`p₁ :: ps`. -/
def pathDelta : P → List P → P
  | p₁, [] => p₁
  | p₁, p₂ :: ps => de p₁ (pathDelta p₂ ps)
@[simp, grind =] lemma pathDelta_nil (p₁ : P) : pathDelta p₁ [] = p₁ := rfl
@[simp, grind =] lemma pathDelta_cons (p₁ p₂ : P) (ps : List P) :
    pathDelta p₁ (p₂ :: ps) = de p₁ (pathDelta p₂ ps) := rfl

/-- Iterated `th` endpoint $p_1 \theta_{p_2} \cdots \theta_{p_k}$ of a nonempty list `p₁ :: ps`. -/
def pathTheta (p₁ : P) (ps : List P) : P := thChain ps p₁
@[simp, grind =] lemma pathTheta_nil (p₁ : P) : pathTheta p₁ [] = p₁ := rfl
@[simp, grind =] lemma pathTheta_cons (p₁ p₂ : P) (ps : List P) :
    pathTheta p₁ (p₂ :: ps) = pathTheta (th p₂ p₁) ps := rfl

/-- Along a `projF`-chain `p₁ :: ps`, `pathDelta p₁ ps` collapses to `p₁`. -/
theorem pathDelta_of_isProjChain {p₁ : P} :
    ∀ {ps : List P}, IsProjChain p₁ ps → pathDelta p₁ ps = p₁
  | [], _ => rfl
  | _ :: _, hc => by rw [pathDelta_cons, pathDelta_of_isProjChain hc.2]; exact hc.1.1.symm

/-- Along a `projF`-chain `p₁ :: ps`, `pathTheta p₁ ps` collapses to `chainLast p₁ ps`. -/
theorem pathTheta_of_isProjChain {p₁ : P} :
    ∀ {ps : List P}, IsProjChain p₁ ps → pathTheta p₁ ps = chainLast p₁ ps
  | [], _ => rfl
  | _ :: _, hc => by
    rw [pathTheta_cons, hc.1.2.symm, chainLast_cons]; exact pathTheta_of_isProjChain hc.2

/-- Along a `projF`-chain `p₁ :: ps`, `thChain (p₁ :: ps) p₁` equals `chainLast p₁ ps`. -/
theorem thChain_head_of_isProjChain {p₁ : P} {ps : List P} (hc : IsProjChain p₁ ps) :
    thChain (p₁ :: ps) p₁ = chainLast p₁ ps := by
  rw [thChain_cons, ProjectionAlgebra.th_self]; exact pathTheta_of_isProjChain hc

/-- For any nonempty list `q₁ :: qs` and `t : P`, `thChain (q₁ :: qs) t ≤ chainLast q₁ qs`. -/
theorem paLE_thChain_chainLast (q₁ : P) :
    ∀ (qs : List P) (t : P), paLE (thChain (q₁ :: qs) t) (chainLast q₁ qs)
  | [], t => th_paLE q₁ t
  | q₂ :: qs, t => by
    rw [thChain_cons, chainLast_cons]; exact paLE_thChain_chainLast q₂ qs (th q₁ t)

/-- Along a `projF`-chain `p₁ :: ps`, `deChain (p₁ :: ps) (chainLast p₁ ps)` equals `p₁`. -/
theorem deChain_last_of_isProjChain {p₁ : P} :
    ∀ {ps : List P}, IsProjChain p₁ ps → deChain (p₁ :: ps) (chainLast p₁ ps) = p₁
  | [], _ => ProjectionAlgebra.de_self p₁
  | _ :: _, hc => by
    rw [deChain_cons, chainLast_cons, deChain_last_of_isProjChain hc.2]; exact hc.1.1.symm

/-- For any nonempty list `q₁ :: qs` and `t : P`, `deChain (q₁ :: qs) t ≤ q₁`. -/
theorem paLE_deChain_head (q₁ : P) (qs : List P) (t : P) : paLE (deChain (q₁ :: qs) t) q₁ :=
  de_paLE q₁ (deChain qs t)

/-- First implication of `lem:pkql`: equal `th`-chains on `IsProjChain`s have equal endpoints. -/
theorem thChain_chainLast_eq {p₁ q₁ : P} {ps qs : List P}
    (hp : IsProjChain p₁ ps) (hq : IsProjChain q₁ qs)
    (h : thChain (p₁ :: ps) = thChain (q₁ :: qs)) : chainLast p₁ ps = chainLast q₁ qs := by
  have h1 : paLE (chainLast p₁ ps) (chainLast q₁ qs) := by
    rw [← thChain_head_of_isProjChain hp, congrFun h p₁]; exact paLE_thChain_chainLast q₁ qs p₁
  have h2 : paLE (chainLast q₁ qs) (chainLast p₁ ps) := by
    rw [← thChain_head_of_isProjChain hq, ← congrFun h q₁]; exact paLE_thChain_chainLast p₁ ps q₁
  exact paLE_antisymm h1 h2

/-- Second implication of `lem:pkql`: equal `de`-chains on `IsProjChain`s have equal starts. -/
theorem deChain_head_eq {p₁ q₁ : P} {ps qs : List P}
    (hp : IsProjChain p₁ ps) (hq : IsProjChain q₁ qs)
    (h : deChain (p₁ :: ps) = deChain (q₁ :: qs)) : p₁ = q₁ := by
  have h1 : paLE p₁ q₁ := by
    rw [← deChain_last_of_isProjChain hp, congrFun h (chainLast p₁ ps)]
    exact paLE_deChain_head q₁ qs (chainLast p₁ ps)
  have h2 : paLE q₁ p₁ := by
    rw [← deChain_last_of_isProjChain hq, ← congrFun h (chainLast q₁ qs)]
    exact paLE_deChain_head p₁ ps (chainLast q₁ qs)
  exact paLE_antisymm h1 h2

/-- Injectivity equivalence (`cor:thp=thq`):
$\theta_p = \theta_q \iff \delta_p = \delta_q \iff p = q$. -/
theorem th_eq_iff_de_eq_iff_eq (p q : P) : (th p = th q ↔ de p = de q) ∧ (de p = de q ↔ p = q) := by
  have hth : th p = th q ↔ p = q := ⟨fun h ↦ by
    have h' : thChain [p] = thChain [q] := funext fun t ↦ congrFun h t
    exact thChain_chainLast_eq (isProjChain_nil p) (isProjChain_nil q) h', fun h ↦ by rw [h]⟩
  have hde : de p = de q ↔ p = q := ⟨fun h ↦ by
    have h' : deChain [p] = deChain [q] := funext fun t ↦ congrFun h t
    exact deChain_head_eq (isProjChain_nil p) (isProjChain_nil q) h', fun h ↦ by rw [h]⟩
  exact ⟨hth.trans hde.symm, hde⟩

/-- Injectivity of `p ↦ th p` (`cor:thp=thq`). -/
theorem th_inj : Function.Injective (th : P → P → P) := fun p q h ↦
  ((th_eq_iff_de_eq_iff_eq p q).1.trans (th_eq_iff_de_eq_iff_eq p q).2).mp h

/-- Injectivity of `p ↦ de p` (`cor:thp=thq`). -/
theorem de_inj : Function.Injective (de : P → P → P) := fun p q h ↦
  (th_eq_iff_de_eq_iff_eq p q).2.mp h

theorem th_eq_th_iff {p q : P} : th p = th q ↔ p = q := th_inj.eq_iff
theorem de_eq_de_iff {p q : P} : de p = de q ↔ p = q := de_inj.eq_iff
theorem th_eq_iff_de_eq {p q : P} : th p = th q ↔ de p = de q := (th_eq_iff_de_eq_iff_eq p q).1
end ProjFAndChains

section DRCChainProducts
variable {S : Type u} [DRCSemigroup S]

/-- Characterization of `projF` in `drcProjAlg S` via `DRCSemigroup.d` and `DRCSemigroup.r`. -/
lemma drcProjAlg_projF_iff (p q : Proj S) :
    @projF (Proj S) (drcProjAlg S) p q ↔
      p.1 = DRCSemigroup.d (p.1 * q.1) ∧ q.1 = DRCSemigroup.r (p.1 * q.1) := by
  let _ := drcProjAlg S
  rw [projF_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [drcProjAlg_de, drcDelta_val] using congrArg Subtype.val h1,
      by simpa [drcProjAlg_th, drcTheta_val] using congrArg Subtype.val h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Proj.ext (by simpa [drcProjAlg_de, drcDelta_val] using h1),
      Proj.ext (by simpa [drcProjAlg_th, drcTheta_val] using h2)⟩⟩

private lemma foldl_mul_shift {α : Type*} (g : α → S) (a b : S) (xs : List α) :
    xs.foldl (fun x q ↦ x * g q) (a * b) = a * xs.foldl (fun x q ↦ x * g q) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, mul_assoc]; exact ih (b * g x)

private lemma r_foldl_proj_aux (a : S) (ps : List (Proj S)) :
    DRCSemigroup.r (ps.foldl (fun x q ↦ x * q.1) a) =
      (@thChain (Proj S) (drcProjAlg S) ps ⟨DRCSemigroup.r a, r_mem_projSet a⟩).1 := by
  let _ := drcProjAlg S
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih (a * p.1)]
    have h : (⟨DRCSemigroup.r (a * p.1), r_mem_projSet (a * p.1)⟩ : Proj S) =
        th p ⟨DRCSemigroup.r a, r_mem_projSet a⟩ := by
      apply Proj.ext; simp only [drcProjAlg_th, drcTheta_val]; rw [DRCSemigroup.r_mul_eq]
    rw [h, thChain_cons]

/-- First identity of `lem:Dpp` (`d`):
$D(p_1 \cdots p_k) = p_k\delta_{p_{k-1}}\cdots\delta_{p_1}$. -/
theorem d_foldl_proj (p₁ : Proj S) (ps : List (Proj S)) :
    DRCSemigroup.d (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) =
      (@pathDelta (Proj S) (drcProjAlg S) p₁ ps).1 := by
  let _ := drcProjAlg S
  induction ps generalizing p₁ with
  | nil => rw [List.foldl_nil, pathDelta_nil, Proj.d_eq]
  | cons p₂ ps ih =>
    rw [List.foldl_cons, foldl_mul_shift Subtype.val p₁.1 p₂.1 ps, DRCSemigroup.d_mul_eq, ih p₂]
    rfl

/-- First identity of `lem:Dpp` (`r`):
$R(p_1 \cdots p_k) = p_1\theta_{p_2}\cdots\theta_{p_k}$. -/
theorem r_foldl_proj (p₁ : Proj S) (ps : List (Proj S)) :
    DRCSemigroup.r (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) =
      (@pathTheta (Proj S) (drcProjAlg S) p₁ ps).1 := by
  let _ := drcProjAlg S
  rw [r_foldl_proj_aux p₁.1 ps, show (⟨DRCSemigroup.r p₁.1, r_mem_projSet p₁.1⟩ : Proj S) = p₁ from
    Proj.ext (Proj.r_eq p₁)]
  rfl

/-- Second identity of `lem:Dpp` (`d`):
if $p_1 \mathrel{\mathcal{F}} \cdots \mathrel{\mathcal{F}} p_k$, then $D(p_1 \cdots p_k) = p_1$. -/
theorem d_foldl_proj_of_isProjChain {p₁ : Proj S} {ps : List (Proj S)}
    (hc : @IsProjChain (Proj S) (drcProjAlg S) p₁ ps) :
    DRCSemigroup.d (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) = p₁.1 := by
  let _ := drcProjAlg S; rw [d_foldl_proj p₁ ps, pathDelta_of_isProjChain hc]

/-- Second identity of `lem:Dpp` (`r`):
if $p_1 \mathrel{\mathcal{F}} \cdots \mathrel{\mathcal{F}} p_k$, then $R(p_1 \cdots p_k) = p_k$. -/
theorem r_foldl_proj_of_isProjChain {p₁ : Proj S} {ps : List (Proj S)}
    (hc : @IsProjChain (Proj S) (drcProjAlg S) p₁ ps) :
    DRCSemigroup.r (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) = (chainLast p₁ ps).1 := by
  let _ := drcProjAlg S; rw [r_foldl_proj p₁ ps, pathTheta_of_isProjChain hc]
end DRCChainProducts

/-! ### 6. Morphisms, equivalences, `PACat`, and the functor `projAlgFunctor` -/

/-- A morphism of projection algebras preserving `th` and `de` (`defn:PA`). -/
structure PAHom (P : Type u) (Q : Type v) [ProjectionAlgebra P] [ProjectionAlgebra Q] where
  /-- Underlying function on projections. -/ toFun : P → Q
  /-- Preservation of `th`. -/ map_th : ∀ p q : P, toFun (th p q) = th (toFun p) (toFun q)
  /-- Preservation of `de`. -/ map_de : ∀ p q : P, toFun (de p q) = de (toFun p) (toFun q)

namespace PAHom
/-- Identity projection-algebra morphism on `P`. -/
def id (P : Type u) [ProjectionAlgebra P] : PAHom P P where
  toFun p := p; map_th _ _ := rfl; map_de _ _ := rfl

section HomAPI
variable {P : Type u} {Q : Type v} {R : Type w}
  [ProjectionAlgebra P] [ProjectionAlgebra Q] [ProjectionAlgebra R]
/-- `FunLike` instance for `PAHom`. -/
instance instFunLike : FunLike (PAHom P Q) P Q where
  coe := PAHom.toFun; coe_injective f g h := by cases f; cases g; congr
@[ext] lemma ext {f g : PAHom P Q} (h : ∀ p : P, f p = g p) : f = g := DFunLike.ext f g h
@[simp] lemma toFun_eq_coe (f : PAHom P Q) : f.toFun = f := rfl
@[simp, grind =] lemma map_th' (f : PAHom P Q) (p q : P) :
    f (th p q) = th (f p) (f q) := f.map_th p q
@[simp, grind =] lemma map_de' (f : PAHom P Q) (p q : P) :
    f (de p q) = de (f p) (f q) := f.map_de p q
/-- Projection-algebra morphisms preserve `paLE`. -/
lemma map_paLE (f : PAHom P Q) {p q : P} (h : paLE p q) : paLE (f p) (f q) := by
  rw [paLE_iff, ← f.map_th']; exact congrArg f h
/-- Projection-algebra morphisms preserve `projF`. -/
lemma map_projF (f : PAHom P Q) {p q : P} (h : projF p q) : projF (f p) (f q) := by
  rw [projF_iff, ← f.map_de', ← f.map_th']; exact ⟨congrArg f h.1, congrArg f h.2⟩
/-- Composition of projection-algebra morphisms `g ∘ f`. -/
def comp (g : PAHom Q R) (f : PAHom P Q) : PAHom P R where
  toFun p := g (f p)
  map_th p q := by rw [f.map_th', g.map_th']
  map_de p q := by rw [f.map_de', g.map_de']
@[simp, grind =] lemma id_apply (p : P) : id P p = p := rfl
@[simp, grind =] lemma comp_apply (g : PAHom Q R) (f : PAHom P Q) (p : P) :
    comp g f p = g (f p) := rfl
@[simp] lemma id_comp (f : PAHom P Q) : comp (id Q) f = f := rfl
@[simp] lemma comp_id (f : PAHom P Q) : comp f (id P) = f := rfl
@[simp] lemma comp_assoc {S : Type*} [ProjectionAlgebra S] (h : PAHom R S)
    (g : PAHom Q R) (f : PAHom P Q) : comp h (comp g f) = comp (comp h g) f := rfl
end HomAPI
end PAHom

/-- An isomorphism of projection algebras. -/
structure PAEquiv (P : Type u) (Q : Type v) [ProjectionAlgebra P] [ProjectionAlgebra Q]
    extends P ≃ Q where
  /-- Preservation of `th`. -/ map_th' : ∀ p q : P, toEquiv (th p q) = th (toEquiv p) (toEquiv q)
  /-- Preservation of `de`. -/ map_de' : ∀ p q : P, toEquiv (de p q) = de (toEquiv p) (toEquiv q)

namespace PAEquiv
variable {P : Type u} {Q : Type v} [ProjectionAlgebra P] [ProjectionAlgebra Q]
/-- `EquivLike` instance for `PAEquiv`. -/
instance instEquivLike : EquivLike (PAEquiv P Q) P Q where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁
@[ext] lemma ext {e₁ e₂ : PAEquiv P Q} (h : ∀ p : P, e₁ p = e₂ p) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying projection-algebra morphism of a `PAEquiv`. -/
def toPAHom (e : PAEquiv P Q) : PAHom P Q where
  toFun := e; map_th := e.map_th'; map_de := e.map_de'
@[simp, grind =] lemma toPAHom_apply (e : PAEquiv P Q) (p : P) : e.toPAHom p = e p := rfl
/-- The inverse of a projection-algebra isomorphism. -/
def invEquiv (e : PAEquiv P Q) : PAEquiv Q P where
  toEquiv := e.toEquiv.symm
  map_th' _ _ := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_th', e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply])
  map_de' _ _ := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_de', e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply])
@[simp, grind =] lemma apply_invEquiv_apply (e : PAEquiv P Q) (q : Q) :
    e (e.invEquiv q) = q := e.toEquiv.apply_symm_apply q
@[simp, grind =] lemma invEquiv_apply_apply (e : PAEquiv P Q) (p : P) :
    e.invEquiv (e p) = p := e.toEquiv.symm_apply_apply p
end PAEquiv

/-- The large concrete category `PACat` of projection algebras and projection-algebra
morphisms (`defn:PA`). -/
structure PACat : Type (u + 1) where
  /-- Underlying projection algebra carrier type. -/ carrier : Type u
  /-- Projection algebra structure on `carrier`. -/ [str : ProjectionAlgebra carrier]
attribute [instance] PACat.str

namespace PACat
/-- Coercion from `PACat` to `Type u`. -/
instance instCoeSort : CoeSort PACat.{u} (Type u) := ⟨PACat.carrier⟩
attribute [coe] PACat.carrier
/-- Bundle a type equipped with a `ProjectionAlgebra` instance into an object of `PACat`. -/
abbrev of (P : Type u) [ProjectionAlgebra P] : PACat.{u} := ⟨P⟩
@[simp] lemma coe_of (P : Type u) [ProjectionAlgebra P] : (of P : Type u) = P := rfl
/-- Morphisms in `PACat.{u}` wrapping `PAHom`. -/
@[ext] structure Hom (P Q : PACat.{u}) : Type u where
  /-- Underlying projection-algebra morphism. -/ hom' : PAHom P Q
/-- `Category` instance on `PACat`. -/
instance instCategory : Category PACat.{u} where
  Hom P Q := Hom P Q; id P := ⟨PAHom.id P⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `PACat`. -/
instance instConcreteCategory : ConcreteCategory PACat.{u} (PAHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract the underlying `PAHom` from a morphism in `PACat`. -/
abbrev Hom.hom {P Q : PACat.{u}} (f : Hom P Q) : PAHom P Q :=
  ConcreteCategory.hom (C := PACat.{u}) f
/-- Bundle a `PAHom` as a morphism in `PACat`. -/
abbrev ofHom {P Q : Type u} [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) :
    of P ⟶ of Q := ConcreteCategory.ofHom (C := PACat.{u}) f
@[ext] lemma ext {P Q : PACat.{u}} {f g : P ⟶ Q} (w : ∀ p : P, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {P Q : PACat.{u}} {f g : P ⟶ Q} (hf : f.hom = g.hom) : f = g := Hom.ext hf
@[simp, grind =] lemma hom_id {P : PACat.{u}} : (𝟙 P : P ⟶ P).hom = PAHom.id P := rfl
@[simp, grind =] lemma hom_comp {P Q R : PACat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma hom_ofHom {P Q : Type u} [ProjectionAlgebra P] [ProjectionAlgebra Q]
    (f : PAHom P Q) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_hom {P Q : PACat.{u}} (f : P ⟶ Q) : ofHom f.hom = f := rfl
/-- Construct an isomorphism in `PACat.{u}` from a `PAEquiv`. -/
def isoMk {P Q : PACat.{u}} (e : PAEquiv P Q) : P ≅ Q where
  hom := ⟨e.toPAHom⟩; inv := ⟨e.invEquiv.toPAHom⟩
  hom_inv_id := ext fun p ↦ e.invEquiv_apply_apply p
  inv_hom_id := ext fun q ↦ e.apply_invEquiv_apply q
@[simp, grind =] lemma isoMk_hom {P Q : PACat.{u}} (e : PAEquiv P Q) :
    (isoMk e).hom = ⟨e.toPAHom⟩ := rfl
@[simp, grind =] lemma isoMk_inv {P Q : PACat.{u}} (e : PAEquiv P Q) :
    (isoMk e).inv = ⟨e.invEquiv.toPAHom⟩ := rfl
end PACat

section FunctorConstruction
/-- Projection-algebra morphism $\mathbf{P}(f) : \mathbf{P}(S) \to \mathbf{P}(T)$ induced by a
DRC-morphism `f : DRCHom S T`. -/
def bPHom {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T] (f : DRCHom S T) :
    @PAHom (Proj S) (Proj T) (drcProjAlg S) (drcProjAlg T) :=
  let _ := drcProjAlg S
  let _ := drcProjAlg T
  { toFun := fun p ↦ ⟨f p.1, by rw [← f.map_d', p.2]⟩
    map_th := fun _ _ ↦ Proj.ext (by simp only [drcProjAlg_th, drcTheta_val, f.map_r', f.map_mul'])
    map_de := fun _ _ ↦ Proj.ext (by
      simp only [drcProjAlg_de, drcDelta_val, f.map_d', f.map_mul']) }

@[simp, grind =] lemma bPHom_apply_val {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (p : Proj S) : (bPHom f p).1 = f p.1 := rfl

/-- The functor $\mathbf{P} : \mathbf{DRC} \to \mathbf{PA}$ sending each DRC-semigroup `S` to
its projection algebra `drcProjAlg S` (`prop:Pfunc`). -/
def projAlgFunctor : DRCCat.{u} ⥤ PACat.{u} where
  obj S := @PACat.of (Proj S.carrier) (drcProjAlg S.carrier)
  map {S T} f := @PACat.ofHom (Proj S.carrier) (Proj T.carrier)
    (drcProjAlg S.carrier) (drcProjAlg T.carrier) (bPHom f.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The underlying carrier of `projAlgFunctor.obj S` is `Proj S.carrier`. -/
lemma projAlgFunctor_obj_carrier (S : DRCCat.{u}) :
    (projAlgFunctor.obj S : Type u) = Proj S.carrier := rfl

@[simp, grind =] lemma projAlgFunctor_map_apply_val {S T : DRCCat.{u}} (f : S ⟶ T)
    (p : Proj S.carrier) : ((projAlgFunctor.map f) p).1 = f p.1 := rfl
end FunctorConstruction

/-! ### 7. Concrete nontrivial `projF` witness on `RectBandTwo` -/

namespace RectBandTwo
/-- In `drcProjAlg RectBandTwo`, the distinct non-commuting projections `(0, 0)` and `(1, 1)`
satisfy the `projF` relation while being `paLE`-incomparable. -/
theorem exists_nontrivial_projF_rectBandTwo :
    ∃ p q : Proj RectBandTwo, p ≠ q ∧ p.1 * q.1 ≠ q.1 * p.1 ∧
      @projF (Proj RectBandTwo) (drcProjAlg RectBandTwo) p q ∧
      ¬ @paLE (Proj RectBandTwo) (drcProjAlg RectBandTwo) p q := by
  let _ := drcProjAlg RectBandTwo
  refine ⟨⟨⟨0, 0⟩, rfl⟩, ⟨⟨1, 1⟩, rfl⟩, ?_, ?_, ⟨Proj.ext rfl, Proj.ext rfl⟩, ?_⟩
  · intro h; exact absurd (congrArg Subtype.val h) (by decide)
  · decide
  · intro h; exact absurd (congrArg Subtype.val h) (by decide)
end RectBandTwo

end Papers.arxiv_2411_06633
