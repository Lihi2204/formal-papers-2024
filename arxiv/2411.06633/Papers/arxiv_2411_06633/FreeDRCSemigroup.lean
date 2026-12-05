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

public import PaperLib.GroupTheory.Semigroup.Presentation
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2411_06633.Correspondence

/-!
# Free Projection-Generated DRC-Semigroups

Formalization of Sections 8.1–8.2 (`\label{subsect:FP}` and `\label{subsect:adjoint}`) of
`DRC.tex`: the presentation `FreeDRC P` ($\mathbf{F}(P) = \langle X_P \mid R_P \rangle$) and
the transformation-pair subsemigroup `FundDRC P` ($\mathbb{M}(P)$) inside `TransPair P`, normal
forms via path words `pathWord`, the surjective DRC-homomorphism `psiDRCHom`, the
`DRCSemigroup` structures on `FreeDRC P` and `FundDRC P`, `IsProjGenerated`, the projection
algebra isomorphisms `freeDRCPAEquiv` and `fundDRCPAEquiv`, the functor
`freeDRCFunctor : PACat ⥤ DRCCat`, the universal lifting property `freeDRCLift`, the
adjunction `freeDRCAdjunction : freeDRCFunctor ⊣ projAlgFunctor`, and coreflectivity
`instCoreflectiveFreeDRCFunctor`.

## Main declarations

- **Presentation and transformation-pair semigroup**: `FreeDRCRel`, `freeDRCRels`, `FreeDRC`,
  `freeDRCMk`, `freeDRCOf`, `TransPair`, `hatProj`, `fundDRCSubsemigroup`, `FundDRC`,
  `fundDRCOf`, `psiFreeHom`, `freeDRCRels_subset_ker_psi`, `psiMulHom`, `psiMulHom_surjective`.
- **Path-word calculus and DRC-structure**: `con_of_mul_of_de_th`, `pathWord`, `pathConcat`,
  `con_exists_pathWord`, `hatPath`, `hatPath_eq_hatPath_endpoints`,
  `freeDRCMk_pathWord_eq_endpoints`, `freeDRCD`, `freeDRCR`, `fundDRCD`, `fundDRCR`,
  `con_of_mul_pathWord`, `con_pathWord_mul_of`, `con_pathWord_mul_pathWord`,
  `instDRCSemigroupFreeDRC`, `instDRCSemigroupFundDRC`, `psiDRCHom`.
- **Projection generation and projection algebra**: `IsProjGenerated`,
  `isProjGenerated_freeDRC`, `isProjGenerated_fundDRC`, `freeDRCPAEquiv`, `fundDRCPAEquiv`,
  `projFreeEquivProjFund`.
- **Functor, universal property, and coreflective adjunction**: `freeDRCHom`, `freeDRCFunctor`,
  `freeDRCUnitIso`, `freeDRCLift`, `existsUnique_freeDRCLift`, `freeDRCAdjunction`,
  `freeDRCFunctorFullyFaithful`, `instCoreflectiveFreeDRCFunctor`.

## Source correspondence

- `DRC.tex`, Section 8 (`\label{sect:PGP}`, lines 2279–2718):
  - Subsection 8.1 (`\label{subsect:FP}`, lines 2316–2583): `(R1)`–`(R3)` (`FreeDRCRel`,
    `freeDRCRels`, `FreeDRC`), `TransPair`, `FundDRC`, `psiFreeHom`, `freeDRCRels_subset_ker_psi`,
    `psiMulHom`, `\label{lem:xp'xq'}` (`con_of_mul_of_de_th`), `\label{lem:wp}`
    (`con_exists_pathWord`), `\label{lem:whpq}` (`hatPath_eq_hatPath_endpoints`,
    `freeDRCMk_pathWord_eq_endpoints`), `\eqref{eq:DRwp}` (`freeDRCD`, `freeDRCR`, `fundDRCD`,
    `fundDRCR`), `\eqref{eq:DRPhi}` (`psiDRCHom`), `\label{lem:wprest}` (`con_of_mul_pathWord`,
    `con_pathWord_mul_of`), `\label{lem:wpwq}` (`con_pathWord_mul_pathWord`), `\label{prop:SP}`
    (`instDRCSemigroupFreeDRC`), `\label{thm:FPMP}` (`isProjGenerated_freeDRC`,
    `isProjGenerated_fundDRC`, `freeDRCPAEquiv`, `fundDRCPAEquiv`, `projFreeEquivProjFund`).
  - Subsection 8.2 (`\label{subsect:adjoint}`, lines 2597–2718): `\eqref{eq:Fphi}` (`freeDRCHom`),
    `\label{prop:free1}` and `\label{rem:P=PFP}` (`freeDRCFunctor`, `freeDRCUnitIso`),
    `\label{prop:free2}` (`freeDRCLift`, `existsUnique_freeDRCLift`), `\label{thm:free}`
    (`freeDRCAdjunction`, `freeDRCFunctorFullyFaithful`, `instCoreflectiveFreeDRCFunctor`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open ProjectionAlgebra (th de)

universe u v w

/-! ### 1. Presentation `FreeDRC P` and transformation-pair semigroup `FundDRC P` -/

/-- Defining relation predicate on `FreeSemigroup P` generating $R_P$:
`(R1)` $x_p^2 = x_p$, `(R2)` $x_p x_q = x_p x_{p\theta_q}$,
and `(R3)` $x_p x_q = x_{q\delta_p} x_q$. -/
inductive FreeDRCRel {P : Type u} [ProjectionAlgebra P] :
    FreeSemigroup P → FreeSemigroup P → Prop
  /-- `(R1)`: $x_p^2 = x_p$. -/
  | r1 (p : P) : FreeDRCRel (FreeSemigroup.of p * FreeSemigroup.of p) (FreeSemigroup.of p)
  /-- `(R2)`: $x_p x_q = x_p x_{p\theta_q}$. -/
  | r2 (p q : P) : FreeDRCRel (FreeSemigroup.of p * FreeSemigroup.of q)
      (FreeSemigroup.of p * FreeSemigroup.of (th q p))
  /-- `(R3)`: $x_p x_q = x_{q\delta_p} x_q$. -/
  | r3 (p q : P) : FreeDRCRel (FreeSemigroup.of p * FreeSemigroup.of q)
      (FreeSemigroup.of (de p q) * FreeSemigroup.of q)

/-- The set $R_P \subseteq X_P^+ \times X_P^+$ of defining relations for `FreeDRC P`. -/
def freeDRCRels (P : Type u) [ProjectionAlgebra P] :
    Set (FreeSemigroup P × FreeSemigroup P) :=
  {r | FreeDRCRel r.1 r.2}

@[simp, grind =] lemma mem_freeDRCRels_iff {P : Type u} [ProjectionAlgebra P]
    {u v : FreeSemigroup P} : (u, v) ∈ freeDRCRels P ↔ FreeDRCRel u v := Iff.rfl

/-- The free projection-generated DRC-semigroup $\mathbf{F}(P) = \langle X_P \mid R_P \rangle$
on a projection algebra `P`. -/
def FreeDRC (P : Type u) [ProjectionAlgebra P] : Type u :=
  PresentedSemigroup (freeDRCRels P)

/-- Semigroup structure on `FreeDRC P`. -/
instance instSemigroupFreeDRC {P : Type u} [ProjectionAlgebra P] : Semigroup (FreeDRC P) :=
  PresentedSemigroup.instSemigroup (freeDRCRels P)

/-- Canonical quotient homomorphism $X_P^+ \to \mathbf{F}(P)$ sending a word to its congruence
class. -/
def freeDRCMk (P : Type u) [ProjectionAlgebra P] : FreeSemigroup P →ₙ* FreeDRC P :=
  PresentedSemigroup.mk (freeDRCRels P)

section FreeDRCBasic
variable {P : Type u} [ProjectionAlgebra P]

/-- Canonical generator $\overline{x}_p \in \mathbf{F}(P)$ attached to `p : P`. -/
def freeDRCOf (p : P) : FreeDRC P := PresentedSemigroup.of (freeDRCRels P) p

@[simp, grind =] lemma freeDRCMk_of (p : P) :
    freeDRCMk P (FreeSemigroup.of p) = freeDRCOf p := rfl

lemma freeDRCMk_eq_iff {u v : FreeSemigroup P} :
    freeDRCMk P u = freeDRCMk P v ↔ SemigroupPresentation.con (freeDRCRels P) u v :=
  PresentedSemigroup.mk_eq_mk_iff

private lemma freeDRC_inductionOn {C : FreeDRC P → Prop} (x : FreeDRC P)
    (h : ∀ w : FreeSemigroup P, C (freeDRCMk P w)) : C x :=
  PresentedSemigroup.inductionOn (freeDRCRels P) x h

/-- Surjectivity of `freeDRCMk P`. -/
theorem freeDRCMk_surjective : Function.Surjective (freeDRCMk P) :=
  PresentedSemigroup.surjective_mk (freeDRCRels P)

/-- Semigroup homomorphisms out of `FreeDRC P` are determined on generators `freeDRCOf p`. -/
@[ext] theorem freeDRC_hom_ext {S : Type v} [Semigroup S] {φ ψ : FreeDRC P →ₙ* S}
    (h : ∀ p : P, φ (freeDRCOf p) = ψ (freeDRCOf p)) : φ = ψ :=
  PresentedSemigroup.ext h

private lemma con_r1 (p : P) :
    SemigroupPresentation.con (freeDRCRels P) (FreeSemigroup.of p * FreeSemigroup.of p)
      (FreeSemigroup.of p) :=
  SemigroupPresentation.con_of_mem (FreeDRCRel.r1 p)

private lemma con_r2 (p q : P) :
    SemigroupPresentation.con (freeDRCRels P) (FreeSemigroup.of p * FreeSemigroup.of q)
      (FreeSemigroup.of p * FreeSemigroup.of (th q p)) :=
  SemigroupPresentation.con_of_mem (FreeDRCRel.r2 p q)

private lemma con_r3 (p q : P) :
    SemigroupPresentation.con (freeDRCRels P) (FreeSemigroup.of p * FreeSemigroup.of q)
      (FreeSemigroup.of (de p q) * FreeSemigroup.of q) :=
  SemigroupPresentation.con_of_mem (FreeDRCRel.r3 p q)

@[simp] lemma freeDRCOf_mul_self (p : P) : freeDRCOf p * freeDRCOf p = freeDRCOf p :=
  freeDRCMk_eq_iff.mpr (con_r1 p)

lemma freeDRCOf_mul_th (p q : P) : freeDRCOf p * freeDRCOf q = freeDRCOf p * freeDRCOf (th q p) :=
  freeDRCMk_eq_iff.mpr (con_r2 p q)

lemma freeDRCOf_mul_de (p q : P) : freeDRCOf p * freeDRCOf q = freeDRCOf (de p q) * freeDRCOf q :=
  freeDRCMk_eq_iff.mpr (con_r3 p q)
end FreeDRCBasic

/-- Concrete carrier for $\mathcal{T}_P \times \mathcal{T}_P^{\mathrm{op}}$: pairs `(fst, snd)`
of self-maps of `P` with product `(α, α') * (β, β') = (β ∘ α, α' ∘ β')`. -/
@[ext] structure TransPair (P : Type u) : Type u where
  /-- First (right-acting) transformation coordinate. -/ fst : P → P
  /-- Second (opposite right-acting) transformation coordinate. -/ snd : P → P

/-- Semigroup structure on `TransPair P` representing
$\mathcal{T}_P \times \mathcal{T}_P^{\mathrm{op}}$. -/
instance instSemigroupTransPair (P : Type u) : Semigroup (TransPair P) where
  mul a b := ⟨b.fst ∘ a.fst, a.snd ∘ b.snd⟩
  mul_assoc _ _ _ := rfl

@[simp, grind =] lemma transPair_mul_fst {P : Type u} (a b : TransPair P) :
    (a * b).fst = b.fst ∘ a.fst := rfl

@[simp, grind =] lemma transPair_mul_snd {P : Type u} (a b : TransPair P) :
    (a * b).snd = a.snd ∘ b.snd := rfl

/-- Generating pair $\widehat{p} = (\theta_p, \delta_p) \in \mathcal{T}_P \times
\mathcal{T}_P^{\mathrm{op}}$ for `p : P`. -/
def hatProj {P : Type u} [ProjectionAlgebra P] (p : P) : TransPair P := ⟨th p, de p⟩

@[simp, grind =] lemma hatProj_fst {P : Type u} [ProjectionAlgebra P] (p : P) :
    (hatProj p).fst = th p := rfl

@[simp, grind =] lemma hatProj_snd {P : Type u} [ProjectionAlgebra P] (p : P) :
    (hatProj p).snd = de p := rfl

/-- The subsemigroup $\mathbb{M}(P) \le \mathcal{T}_P \times \mathcal{T}_P^{\mathrm{op}}$
generated by $\{\widehat{p} \mid p \in P\}$. -/
def fundDRCSubsemigroup (P : Type u) [ProjectionAlgebra P] : Subsemigroup (TransPair P) :=
  Subsemigroup.closure (Set.range (hatProj (P := P)))

/-- Carrier type of the concrete semigroup $\mathbb{M}(P) = \langle \widehat{p} \mid p \in P
\rangle$. -/
def FundDRC (P : Type u) [ProjectionAlgebra P] : Type u := fundDRCSubsemigroup P

/-- Semigroup structure on `FundDRC P`. -/
instance instSemigroupFundDRC {P : Type u} [ProjectionAlgebra P] : Semigroup (FundDRC P) :=
  inferInstanceAs <| Semigroup (fundDRCSubsemigroup P)

section FundDRCBasic
variable {P : Type u} [ProjectionAlgebra P]

/-- Underlying transformation pair in `TransPair P` of an element of `FundDRC P`. -/
def FundDRC.val (x : FundDRC P) : TransPair P := x.1

/-- Extensionality for elements of `FundDRC P` via their underlying `TransPair P`. -/
@[ext] lemma FundDRC.ext {x y : FundDRC P} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp, grind =] lemma fundDRC_val_mul (x y : FundDRC P) : (x * y).val = x.val * y.val := rfl

/-- Canonical generator $\widehat{p} \in \mathbb{M}(P)$ attached to `p : P`. -/
def fundDRCOf (p : P) : FundDRC P :=
  ⟨hatProj p, Subsemigroup.subset_closure ⟨p, rfl⟩⟩

@[simp, grind =] lemma fundDRCOf_val (p : P) : (fundDRCOf p).val = hatProj p := rfl
@[simp, grind =] lemma fundDRCOf_val_fst (p : P) : (fundDRCOf p).val.fst = th p := rfl
@[simp, grind =] lemma fundDRCOf_val_snd (p : P) : (fundDRCOf p).val.snd = de p := rfl

lemma fundDRC_closure_induction {C : FundDRC P → Prop} (x : FundDRC P)
    (hgen : ∀ p : P, C (fundDRCOf p))
    (hmul : ∀ a b : FundDRC P, C a → C b → C (a * b)) : C x := by
  rcases x with ⟨t, ht⟩
  refine Subsemigroup.closure_induction (s := Set.range (hatProj (P := P)))
    (p := fun y hy ↦ C ⟨y, hy⟩) ?_ ?_ ht
  · rintro _ ⟨p, rfl⟩; exact hgen p
  · intro _ _ ha hb iha ihb; exact hmul ⟨_, ha⟩ ⟨_, hb⟩ iha ihb
end FundDRCBasic

section PsiHom
/-- Canonical semigroup homomorphism $\psi : X_P^+ \to \mathbb{M}(P)$ sending $x_p$ to
$\widehat{p}$. -/
def psiFreeHom (P : Type u) [ProjectionAlgebra P] : FreeSemigroup P →ₙ* FundDRC P :=
  FreeSemigroup.lift fundDRCOf

lemma psiFreeHom_def (P : Type u) [ProjectionAlgebra P] :
    psiFreeHom P = FreeSemigroup.lift fundDRCOf := rfl

@[simp, grind =] lemma psiFreeHom_of {P : Type u} [ProjectionAlgebra P] (p : P) :
    psiFreeHom P (FreeSemigroup.of p) = fundDRCOf p := rfl

/-- Every defining relation in $R_P$ lies in the kernel of $\psi : X_P^+ \to \mathbb{M}(P)$. -/
theorem freeDRCRels_subset_ker_psi (P : Type u) [ProjectionAlgebra P] :
    ∀ ⦃u v : FreeSemigroup P⦄, (u, v) ∈ freeDRCRels P → psiFreeHom P u = psiFreeHom P v := by
  intro u v huv
  rw [mem_freeDRCRels_iff] at huv
  cases huv with
  | r1 p =>
    apply FundDRC.ext; apply TransPair.ext
    · simp only [psiFreeHom_def, map_mul, FreeSemigroup.lift_of, fundDRC_val_mul,
        transPair_mul_fst, fundDRCOf_val_fst, th_comp_th]
    · simp only [psiFreeHom_def, map_mul, FreeSemigroup.lift_of, fundDRC_val_mul,
        transPair_mul_snd, fundDRCOf_val_snd, de_comp_de]
  | r2 p q =>
    apply FundDRC.ext; apply TransPair.ext
    · simp only [psiFreeHom_def, map_mul, FreeSemigroup.lift_of, fundDRC_val_mul,
        transPair_mul_fst, fundDRCOf_val_fst, ProjectionAlgebra.th_comp_th_th q p]
    · simp only [psiFreeHom_def, map_mul, FreeSemigroup.lift_of, fundDRC_val_mul,
        transPair_mul_snd, fundDRCOf_val_snd, ProjectionAlgebra.de_comp_de_th p q]
  | r3 p q =>
    apply FundDRC.ext; apply TransPair.ext
    · simp only [psiFreeHom_def, map_mul, FreeSemigroup.lift_of, fundDRC_val_mul,
        transPair_mul_fst, fundDRCOf_val_fst, ProjectionAlgebra.th_comp_th_de q p]
    · simp only [psiFreeHom_def, map_mul, FreeSemigroup.lift_of, fundDRC_val_mul,
        transPair_mul_snd, fundDRCOf_val_snd, ProjectionAlgebra.de_comp_de_de p q]

/-- Surjective semigroup homomorphism $\Psi : \mathbf{F}(P) \to \mathbb{M}(P)$ induced by
$\psi$. -/
def psiMulHom (P : Type u) [ProjectionAlgebra P] : FreeDRC P →ₙ* FundDRC P :=
  PresentedSemigroup.lift fundDRCOf (fun _ _ h ↦ freeDRCRels_subset_ker_psi P h)

@[simp, grind =] lemma psiMulHom_of {P : Type u} [ProjectionAlgebra P] (p : P) :
    psiMulHom P (freeDRCOf p) = fundDRCOf p := rfl

@[simp, grind =] lemma psiMulHom_mk {P : Type u} [ProjectionAlgebra P] (w : FreeSemigroup P) :
    psiMulHom P (freeDRCMk P w) = psiFreeHom P w := rfl

/-- Surjectivity of $\psi : X_P^+ \to \mathbb{M}(P)$. -/
theorem psiFreeHom_surjective (P : Type u) [ProjectionAlgebra P] :
    Function.Surjective (psiFreeHom P) := by
  intro x
  induction x using fundDRC_closure_induction with
  | hgen p => exact ⟨FreeSemigroup.of p, rfl⟩
  | hmul _ _ iha ihb =>
    rcases iha with ⟨u, rfl⟩; rcases ihb with ⟨v, rfl⟩
    exact ⟨u * v, map_mul (psiFreeHom P) u v⟩

/-- Surjectivity of $\Psi : \mathbf{F}(P) \to \mathbb{M}(P)$. -/
theorem psiMulHom_surjective (P : Type u) [ProjectionAlgebra P] :
    Function.Surjective (psiMulHom P) := fun x ↦
  let ⟨w, hw⟩ := psiFreeHom_surjective P x
  ⟨freeDRCMk P w, hw⟩
end PsiHom

/-! ### 2. Path words, endpoint lemma, unary operations, and restrictions -/

section PathWords
variable {P : Type u} [ProjectionAlgebra P]

/-- Reduced pair congruence $x_p x_q \sim x_{q\delta_p} x_{p\theta_q}$. -/
theorem con_of_mul_of_de_th (p q : P) :
    SemigroupPresentation.con (freeDRCRels P) (FreeSemigroup.of p * FreeSemigroup.of q)
      (FreeSemigroup.of (de p q) * FreeSemigroup.of (th q p)) := by
  have h1 := con_r2 p q
  have h2 := con_r3 p (th q p)
  rw [de_th_de p q] at h2
  exact h1.trans h2

/-- Generator product reduction $\overline{x}_p \overline{x}_q =
\overline{x}_{q\delta_p} \overline{x}_{p\theta_q}$ in `FreeDRC P`. -/
lemma freeDRCOf_mul_eq_de_th (p q : P) :
    freeDRCOf p * freeDRCOf q = freeDRCOf (de p q) * freeDRCOf (th q p) :=
  freeDRCMk_eq_iff.mpr (con_of_mul_of_de_th p q)

/-- The word $w_{\mathbf{p}} = x_{p_1}\cdots x_{p_k} \in X_P^+$ associated to a path
$\mathbf{p} \in \mathcal{P}(P)$. -/
def pathWord (a : PathCat P) : FreeSemigroup P := ⟨a.head, a.tail⟩

lemma pathWord_def (a : PathCat P) : pathWord a = ⟨a.head, a.tail⟩ := rfl

@[simp, grind =] lemma pathWord_singleton (p : P) :
    pathWord (PathCat.singleton p) = FreeSemigroup.of p := rfl

@[simp, grind =] lemma pathWord_pair {p q : P} (h : projF p q) :
    pathWord (PathCat.pair h) = FreeSemigroup.of p * FreeSemigroup.of q := rfl

@[simp, grind =] lemma pathWord_firstLetter (a : PathCat P) :
    (pathWord a).firstLetter = a.head := rfl

@[simp, grind =] lemma pathWord_lastLetter (a : PathCat P) :
    (pathWord a).lastLetter = chainLast a.head a.tail := rfl

/-- Path concatenation $\mathbf{p} \oplus \mathbf{q} = (p_1, \dots, p_k, q_1, \dots, q_l)$ for
paths with $p_k \mathrel{\mathcal{F}} q_1$. -/
def pathConcat {a b : PathCat P} (h : projF (chainLast a.head a.tail) b.head) : PathCat P :=
  ⟨a.head, a.tail ++ b.head :: b.tail, a.chain.append ⟨h, b.chain⟩ rfl⟩

@[simp, grind =] lemma pathConcat_head {a b : PathCat P}
    (h : projF (chainLast a.head a.tail) b.head) : (pathConcat h).head = a.head := rfl

@[simp, grind =] lemma pathConcat_tail {a b : PathCat P}
    (h : projF (chainLast a.head a.tail) b.head) :
    (pathConcat h).tail = a.tail ++ b.head :: b.tail := rfl

@[grind =] lemma chainLast_pathConcat {a b : PathCat P}
    (h : projF (chainLast a.head a.tail) b.head) :
    chainLast (pathConcat h).head (pathConcat h).tail = chainLast b.head b.tail :=
  (chainLast_append (p₁ := a.head) a.tail (b.head :: b.tail) rfl).trans
    (chainLast_cons (chainLast a.head a.tail) b.head b.tail)

@[simp, grind =] lemma pathWord_pathConcat {a b : PathCat P}
    (h : projF (chainLast a.head a.tail) b.head) :
    pathWord (pathConcat h) = pathWord a * pathWord b := rfl

private lemma con_snoc_r2 (x : P) (xs : List P) (y : P) :
    SemigroupPresentation.con (freeDRCRels P)
      (FreeSemigroup.mk x xs * FreeSemigroup.of y)
      (FreeSemigroup.mk x xs * FreeSemigroup.of (th y (chainLast x xs))) := by
  induction xs generalizing x with
  | nil => exact con_r2 x y
  | cons z zs ih =>
    have hmul : FreeSemigroup.mk x (z :: zs) * FreeSemigroup.of y =
        FreeSemigroup.of x * (FreeSemigroup.mk z zs * FreeSemigroup.of y) := rfl
    have hmul' : FreeSemigroup.mk x (z :: zs) *
        FreeSemigroup.of (th y (chainLast x (z :: zs))) =
        FreeSemigroup.of x *
          (FreeSemigroup.mk z zs * FreeSemigroup.of (th y (chainLast z zs))) := by
      rw [chainLast_cons]; rfl
    rw [hmul, hmul']
    exact (SemigroupPresentation.con (freeDRCRels P)).mul
      ((SemigroupPresentation.con (freeDRCRels P)).refl _) (ih z)

private lemma paLE_last_of_forall₂ {p₁ q₁ : P} {ps qs : List P}
    (h : List.Forall₂ paLE (p₁ :: ps) (q₁ :: qs)) :
    paLE (chainLast p₁ ps) (chainLast q₁ qs) := by
  induction ps generalizing p₁ q₁ qs with
  | nil => cases h with | cons h1 htail => cases htail; exact h1
  | cons p₂ ps ih =>
    cases h with | cons _ htail =>
    cases htail with | cons h2 htail' =>
    simpa [chainLast_cons] using ih (List.Forall₂.cons h2 htail')

private lemma forall₂_paLE_trans {xs ys zs : List P}
    (h1 : List.Forall₂ paLE xs ys) (h2 : List.Forall₂ paLE ys zs) :
    List.Forall₂ paLE xs zs := by
  induction h1 generalizing zs with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hxy _ ih =>
    cases h2 with | cons hyz h2' => exact List.Forall₂.cons (paLE_trans hxy hyz) (ih h2')

private lemma forall₂_paLE_refl (xs : List P) : List.Forall₂ paLE xs xs := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih => exact List.Forall₂.cons (paLE_refl x) ih

private lemma forall₂_paLE_append {xs₁ xs₂ ys₁ ys₂ : List P}
    (h1 : List.Forall₂ paLE xs₁ ys₁) (h2 : List.Forall₂ paLE xs₂ ys₂) :
    List.Forall₂ paLE (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hxy _ ih => exact List.Forall₂.cons hxy ih

private lemma con_exists_pathWord_len :
    ∀ (n : ℕ) (p₁ : P) (ps : List P), ps.length = n →
      ∃ a : PathCat P,
        SemigroupPresentation.con (freeDRCRels P) ⟨p₁, ps⟩ (pathWord a) ∧
          List.Forall₂ paLE a.toList (p₁ :: ps)
  | 0, p₁, ps, hlen => by
    obtain rfl : ps = [] := List.length_eq_zero_iff.mp hlen
    exact ⟨PathCat.singleton p₁, (SemigroupPresentation.con (freeDRCRels P)).refl _,
      List.Forall₂.cons (paLE_refl p₁) List.Forall₂.nil⟩
  | n + 1, p₁, ps, hlen => by
    rcases ps.eq_nil_or_concat with rfl | ⟨ps', q, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append, List.length_append, List.length_singleton] at hlen
      have hps' : ps'.length = n := Nat.succ.inj hlen
      rcases ps'.eq_nil_or_concat with rfl | ⟨ps₀, r, rfl⟩
      · exact ⟨PathCat.pair (projF_de_th p₁ q),
          con_of_mul_of_de_th p₁ q,
          List.Forall₂.cons (de_paLE p₁ q)
            (List.Forall₂.cons (th_paLE q p₁) List.Forall₂.nil)⟩
      · simp_rw [List.concat_eq_append] at hps' ⊢
        set r'' := de r q
        set q'' := th q r
        have hstep1 : SemigroupPresentation.con (freeDRCRels P)
            (FreeSemigroup.mk p₁ ((ps₀ ++ [r]) ++ [q]))
            (FreeSemigroup.mk p₁ (ps₀ ++ [r'']) * FreeSemigroup.of q'') := by
          have hw : FreeSemigroup.mk p₁ ((ps₀ ++ [r]) ++ [q]) =
              FreeSemigroup.mk p₁ ps₀ * (FreeSemigroup.of r * FreeSemigroup.of q) :=
            FreeSemigroup.ext rfl (by simp [List.append_assoc])
          have hw' : FreeSemigroup.mk p₁ (ps₀ ++ [r'']) * FreeSemigroup.of q'' =
              FreeSemigroup.mk p₁ ps₀ * (FreeSemigroup.of r'' * FreeSemigroup.of q'') :=
            FreeSemigroup.ext rfl (by simp)
          rw [hw, hw']
          exact (SemigroupPresentation.con (freeDRCRels P)).mul
            ((SemigroupPresentation.con (freeDRCRels P)).refl _) (con_of_mul_of_de_th r q)
        have hlen' : (ps₀ ++ [r'']).length = n := by simpa using hps'
        obtain ⟨b, hbc, hb_le⟩ := con_exists_pathWord_len n p₁ (ps₀ ++ [r'']) hlen'
        have hlast_le : paLE (chainLast b.head b.tail) r'' := by
          have h' := paLE_last_of_forall₂ hb_le
          rwa [show chainLast p₁ (ps₀ ++ [r'']) = r'' from
            chainLast_append ps₀ [r''] rfl] at h'
        have hproj : projF (chainLast b.head b.tail) (th q'' (chainLast b.head b.tail)) :=
          projF_th_of_projF_paLE (projF_de_th r q) hlast_le
        let a : PathCat P := ⟨b.head, b.tail ++ [th q'' (chainLast b.head b.tail)],
          b.chain.append ⟨hproj, isProjChain_nil _⟩ rfl⟩
        have hstep2 : SemigroupPresentation.con (freeDRCRels P)
            (FreeSemigroup.mk p₁ (ps₀ ++ [r'']) * FreeSemigroup.of q'') (pathWord a) := by
          have ha_word :
              pathWord a = pathWord b * FreeSemigroup.of (th q'' (chainLast b.head b.tail)) :=
            rfl
          rw [ha_word]
          exact ((SemigroupPresentation.con (freeDRCRels P)).mul hbc
            ((SemigroupPresentation.con (freeDRCRels P)).refl _)).trans
            (con_snoc_r2 b.head b.tail q'')
        have hq_le : paLE (th q'' (chainLast b.head b.tail)) q :=
          paLE_trans (th_paLE q'' _) (th_paLE q r)
        have ha_le : List.Forall₂ paLE a.toList (p₁ :: (ps₀ ++ [r]) ++ [q]) := by
          have hsub : List.Forall₂ paLE b.toList (p₁ :: ps₀ ++ [r]) :=
            forall₂_paLE_trans hb_le (List.Forall₂.cons (paLE_refl p₁)
              (forall₂_paLE_append (forall₂_paLE_refl ps₀)
                (List.Forall₂.cons (de_paLE r q) List.Forall₂.nil)))
          change List.Forall₂ paLE (b.toList ++ [th q'' (chainLast b.head b.tail)])
            ((p₁ :: ps₀ ++ [r]) ++ [q])
          exact forall₂_paLE_append hsub (List.Forall₂.cons hq_le List.Forall₂.nil)
        exact ⟨a, hstep1.trans hstep2, ha_le⟩

/-- Every word `w : FreeSemigroup P` is congruent to `pathWord a` for some `a : PathCat P`,
with componentwise `paLE` domination. -/
theorem con_exists_pathWord (w : FreeSemigroup P) :
    ∃ a : PathCat P,
      SemigroupPresentation.con (freeDRCRels P) w (pathWord a) ∧
        List.Forall₂ paLE a.toList w.toList :=
  con_exists_pathWord_len w.tail.length w.head w.tail rfl

/-- Every element of `FreeDRC P` is represented by `freeDRCMk P (pathWord a)` for some path
`a : PathCat P`. -/
theorem exists_pathWord_eq (x : FreeDRC P) : ∃ a : PathCat P, freeDRCMk P (pathWord a) = x := by
  induction x using freeDRC_inductionOn with | h w =>
  obtain ⟨a, ha, _⟩ := con_exists_pathWord w
  exact ⟨a, (freeDRCMk_eq_iff.mpr ha).symm⟩

/-- Transformation pair $\widehat{\mathbf{p}} = \psi(w_{\mathbf{p}}) \in \mathbb{M}(P)$
associated to a path $\mathbf{p} \in \mathcal{P}(P)$. -/
def hatPath (a : PathCat P) : FundDRC P := psiFreeHom P (pathWord a)

lemma hatPath_def (a : PathCat P) : hatPath a = psiFreeHom P (pathWord a) := rfl

@[simp, grind =] lemma hatPath_singleton (p : P) :
    hatPath (PathCat.singleton p) = fundDRCOf p := rfl

@[grind =] lemma psiMulHom_mk_pathWord (a : PathCat P) :
    psiMulHom P (freeDRCMk P (pathWord a)) = hatPath a := rfl

private lemma foldl_fundDRCOf_val (x : FundDRC P) (ps : List P) :
    (ps.foldl (fun y q ↦ y * fundDRCOf q) x).val = ps.foldl (fun y q ↦ y * hatProj q) x.val := by
  induction ps generalizing x with
  | nil => rfl
  | cons q qs ih => simp only [List.foldl_cons]; exact ih (x * fundDRCOf q)

private lemma foldl_hatProj_fst (x : TransPair P) (ps : List P) :
    (ps.foldl (fun y q ↦ y * hatProj q) x).fst = fun t ↦ thChain ps (x.fst t) := by
  induction ps generalizing x with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons, thChain_cons]
    exact ih (x * hatProj q)

private lemma foldl_hatProj_snd (x : TransPair P) (ps : List P) :
    (ps.foldl (fun y q ↦ y * hatProj q) x).snd = x.snd ∘ deChain ps := by
  induction ps generalizing x with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rw [ih (x * hatProj q)]; rfl

@[simp, grind =] lemma hatPath_val_fst (a : PathCat P) :
    (hatPath a).val.fst = thChain (a.head :: a.tail) := by
  rw [hatPath_def, psiFreeHom_def, pathWord_def, FreeSemigroup.lift_mk_eq_foldl,
    foldl_fundDRCOf_val, foldl_hatProj_fst]
  rfl

@[simp, grind =] lemma hatPath_val_snd (a : PathCat P) :
    (hatPath a).val.snd = deChain (a.head :: a.tail) := by
  rw [hatPath_def, psiFreeHom_def, pathWord_def, FreeSemigroup.lift_mk_eq_foldl,
    foldl_fundDRCOf_val, foldl_hatProj_snd]
  rfl

/-- Every element of `FundDRC P` has the form `hatPath a` for some path `a : PathCat P`. -/
theorem exists_hatPath_eq (x : FundDRC P) : ∃ a : PathCat P, hatPath a = x := by
  obtain ⟨y, rfl⟩ := psiMulHom_surjective P x
  obtain ⟨a, rfl⟩ := exists_pathWord_eq y
  exact ⟨a, rfl⟩

/-- Equal `hatPath` values in `FundDRC P` have equal initial and terminal projections. -/
theorem hatPath_eq_hatPath_endpoints {a b : PathCat P} (h : hatPath a = hatPath b) :
    a.head = b.head ∧ chainLast a.head a.tail = chainLast b.head b.tail := by
  have hfst : thChain (a.head :: a.tail) = thChain (b.head :: b.tail) := by
    simpa [hatPath_val_fst] using congrArg (fun x ↦ x.val.fst) h
  have hsnd : deChain (a.head :: a.tail) = deChain (b.head :: b.tail) := by
    simpa [hatPath_val_snd] using congrArg (fun x ↦ x.val.snd) h
  exact ⟨deChain_head_eq a.chain b.chain hsnd, thChain_chainLast_eq a.chain b.chain hfst⟩

/-- Equal path-word classes in `FreeDRC P` have equal initial and terminal projections. -/
theorem freeDRCMk_pathWord_eq_endpoints {a b : PathCat P}
    (h : freeDRCMk P (pathWord a) = freeDRCMk P (pathWord b)) :
    a.head = b.head ∧ chainLast a.head a.tail = chainLast b.head b.tail :=
  hatPath_eq_hatPath_endpoints (congrArg (psiMulHom P) h)

/-- Domain operation $D$ on `FreeDRC P`. -/
noncomputable def freeDRCD (x : FreeDRC P) : FreeDRC P :=
  freeDRCOf (Classical.choose (exists_pathWord_eq x)).head

/-- Range operation $R$ on `FreeDRC P`. -/
noncomputable def freeDRCR (x : FreeDRC P) : FreeDRC P :=
  freeDRCOf (chainLast (Classical.choose (exists_pathWord_eq x)).head
    (Classical.choose (exists_pathWord_eq x)).tail)

/-- Domain operation $D$ on `FundDRC P`. -/
noncomputable def fundDRCD (x : FundDRC P) : FundDRC P :=
  fundDRCOf (Classical.choose (exists_hatPath_eq x)).head

/-- Range operation $R$ on `FundDRC P`. -/
noncomputable def fundDRCR (x : FundDRC P) : FundDRC P :=
  fundDRCOf (chainLast (Classical.choose (exists_hatPath_eq x)).head
    (Classical.choose (exists_hatPath_eq x)).tail)

@[simp, grind =] lemma freeDRCD_mk_pathWord (a : PathCat P) :
    freeDRCD (freeDRCMk P (pathWord a)) = freeDRCOf a.head :=
  congrArg freeDRCOf (freeDRCMk_pathWord_eq_endpoints
    (Classical.choose_spec (exists_pathWord_eq (freeDRCMk P (pathWord a))))).1

@[simp, grind =] lemma freeDRCR_mk_pathWord (a : PathCat P) :
    freeDRCR (freeDRCMk P (pathWord a)) = freeDRCOf (chainLast a.head a.tail) :=
  congrArg freeDRCOf (freeDRCMk_pathWord_eq_endpoints
    (Classical.choose_spec (exists_pathWord_eq (freeDRCMk P (pathWord a))))).2

@[simp, grind =] lemma freeDRCD_of (p : P) : freeDRCD (freeDRCOf p) = freeDRCOf p :=
  freeDRCD_mk_pathWord (PathCat.singleton p)

@[simp, grind =] lemma freeDRCR_of (p : P) : freeDRCR (freeDRCOf p) = freeDRCOf p :=
  freeDRCR_mk_pathWord (PathCat.singleton p)

@[simp, grind =] lemma fundDRCD_hatPath (a : PathCat P) :
    fundDRCD (hatPath a) = fundDRCOf a.head :=
  congrArg fundDRCOf (hatPath_eq_hatPath_endpoints
    (Classical.choose_spec (exists_hatPath_eq (hatPath a)))).1

@[simp, grind =] lemma fundDRCR_hatPath (a : PathCat P) :
    fundDRCR (hatPath a) = fundDRCOf (chainLast a.head a.tail) :=
  congrArg fundDRCOf (hatPath_eq_hatPath_endpoints
    (Classical.choose_spec (exists_hatPath_eq (hatPath a)))).2

@[simp, grind =] lemma fundDRCD_of (p : P) : fundDRCD (fundDRCOf p) = fundDRCOf p :=
  fundDRCD_hatPath (PathCat.singleton p)

@[simp, grind =] lemma fundDRCR_of (p : P) : fundDRCR (fundDRCOf p) = fundDRCOf p :=
  fundDRCR_hatPath (PathCat.singleton p)

/-- Preservation of `freeDRCD` by `psiMulHom`. -/
@[simp] lemma psiMulHom_freeDRCD (x : FreeDRC P) :
    psiMulHom P (freeDRCD x) = fundDRCD (psiMulHom P x) := by
  obtain ⟨a, rfl⟩ := exists_pathWord_eq x
  rw [freeDRCD_mk_pathWord, psiMulHom_mk_pathWord, fundDRCD_hatPath, psiMulHom_of]

/-- Preservation of `freeDRCR` by `psiMulHom`. -/
@[simp] lemma psiMulHom_freeDRCR (x : FreeDRC P) :
    psiMulHom P (freeDRCR x) = fundDRCR (psiMulHom P x) := by
  obtain ⟨a, rfl⟩ := exists_pathWord_eq x
  rw [freeDRCR_mk_pathWord, psiMulHom_mk_pathWord, fundDRCR_hatPath, psiMulHom_of]

private lemma con_of_mul_list_left (s p : P) (ps : List P) (hs : paLE s p) :
    SemigroupPresentation.con (freeDRCRels P)
      (FreeSemigroup.of s * FreeSemigroup.mk p ps)
      (FreeSemigroup.mk s (leftRestrictTail s ps)) := by
  induction ps using List.reverseRecOn with
  | nil =>
    have h2 := con_r2 s p
    rw [← paLE_eq_th hs] at h2
    exact h2.trans (con_r1 s)
  | append_singleton ps q ih =>
    have hw : FreeSemigroup.of s * FreeSemigroup.mk p (ps ++ [q]) =
        (FreeSemigroup.of s * FreeSemigroup.mk p ps) * FreeSemigroup.of q :=
      FreeSemigroup.ext rfl (by simp)
    have htail : FreeSemigroup.mk s (leftRestrictTail s (ps ++ [q])) =
        FreeSemigroup.mk s (leftRestrictTail s ps) *
          FreeSemigroup.of (th q (chainLast s (leftRestrictTail s ps))) := by
      rw [leftRestrictTail_append]; rfl
    rw [hw, htail]
    have hstep := (SemigroupPresentation.con (freeDRCRels P)).mul ih
      ((SemigroupPresentation.con (freeDRCRels P)).refl (FreeSemigroup.of q))
    exact hstep.trans (con_snoc_r2 s (leftRestrictTail s ps) q)

/-- Left restriction of a path word: $x_s w_{\mathbf{p}} \sim w_{{}_s\downharpoonleft\mathbf{p}}$
for $s \le \mathbf{d}(\mathbf{p})$. -/
theorem con_of_mul_pathWord {s : P} (a : PathCat P) (hs : paLE s a.head) :
    SemigroupPresentation.con (freeDRCRels P) (FreeSemigroup.of s * pathWord a)
      (pathWord (leftRestrictPath a hs)) :=
  con_of_mul_list_left s a.head a.tail hs

private lemma con_list_mul_of_right (t p₁ : P) (ps : List P) (ht : paLE t (chainLast p₁ ps)) :
    SemigroupPresentation.con (freeDRCRels P)
      (FreeSemigroup.mk p₁ ps * FreeSemigroup.of t)
      (FreeSemigroup.mk (rightRestrictPair t p₁ ps).1 (rightRestrictPair t p₁ ps).2) := by
  induction ps generalizing p₁ with
  | nil =>
    rw [chainLast_nil] at ht
    have h3 := con_r3 p₁ t
    rw [← paLE_eq_de ht] at h3
    exact h3.trans (con_r1 t)
  | cons p₂ ps ih =>
    rw [chainLast_cons] at ht
    have hw : FreeSemigroup.mk p₁ (p₂ :: ps) * FreeSemigroup.of t =
        FreeSemigroup.of p₁ * (FreeSemigroup.mk p₂ ps * FreeSemigroup.of t) := rfl
    set res := rightRestrictPair t p₂ ps
    have hih := (SemigroupPresentation.con (freeDRCRels P)).mul
      ((SemigroupPresentation.con (freeDRCRels P)).refl (FreeSemigroup.of p₁)) (ih p₂ ht)
    have hres : SemigroupPresentation.con (freeDRCRels P)
        (FreeSemigroup.of p₁ * FreeSemigroup.mk res.1 res.2)
        (FreeSemigroup.mk (de p₁ res.1) (res.1 :: res.2)) := by
      rcases res with ⟨r₁, rs⟩
      cases rs with
      | nil => exact con_r3 p₁ r₁
      | cons r₂ rs =>
        have ha : FreeSemigroup.of p₁ * FreeSemigroup.mk r₁ (r₂ :: rs) =
            (FreeSemigroup.of p₁ * FreeSemigroup.of r₁) * FreeSemigroup.mk r₂ rs := rfl
        have hb : FreeSemigroup.mk (de p₁ r₁) (r₁ :: r₂ :: rs) =
            (FreeSemigroup.of (de p₁ r₁) * FreeSemigroup.of r₁) * FreeSemigroup.mk r₂ rs := rfl
        rw [ha, hb]
        exact (SemigroupPresentation.con (freeDRCRels P)).mul (con_r3 p₁ r₁)
          ((SemigroupPresentation.con (freeDRCRels P)).refl _)
    rw [hw]
    exact hih.trans hres

/-- Right restriction of a path word: $w_{\mathbf{p}} x_t \sim w_{\mathbf{p}\downharpoonright_t}$
for $t \le \mathbf{r}(\mathbf{p})$. -/
theorem con_pathWord_mul_of (a : PathCat P) {t : P} (ht : paLE t (chainLast a.head a.tail)) :
    SemigroupPresentation.con (freeDRCRels P) (pathWord a * FreeSemigroup.of t)
      (pathWord (rightRestrictPath a ht)) :=
  con_list_mul_of_right t a.head a.tail ht

private lemma con_first_mul_pathWord (a : PathCat P) :
    SemigroupPresentation.con (freeDRCRels P)
      (FreeSemigroup.of a.head * pathWord a) (pathWord a) := by
  have h := con_of_mul_pathWord a (paLE_refl a.head)
  have heq : pathWord (leftRestrictPath a (paLE_refl a.head)) = pathWord a :=
    congrArg pathWord (PathCat.ext rfl (leftRestrictTail_id a.chain))
  exact heq ▸ h

private lemma con_pathWord_mul_last (a : PathCat P) :
    SemigroupPresentation.con (freeDRCRels P)
      (pathWord a * FreeSemigroup.of (chainLast a.head a.tail)) (pathWord a) := by
  have h := con_pathWord_mul_of a (paLE_refl (chainLast a.head a.tail))
  have hid := rightRestrictPair_id a.chain
  have heq : pathWord (rightRestrictPath a (paLE_refl (chainLast a.head a.tail))) = pathWord a :=
    congrArg pathWord (PathCat.ext (congrArg Prod.fst hid) (congrArg Prod.snd hid))
  exact heq ▸ h

/-- Product of two path words:
$w_{\mathbf{p}} w_{\mathbf{q}} \sim
w_{\mathbf{p}\downharpoonright_s \oplus {}_t\downharpoonleft\mathbf{q}}$
where $s = q_1\delta_{p_k}$ and $t = p_k\theta_{q_1}$. -/
theorem con_pathWord_mul_pathWord (a b : PathCat P) :
    let a' := rightRestrictPath a (de_paLE (chainLast a.head a.tail) b.head)
    let b' := leftRestrictPath b (th_paLE b.head (chainLast a.head a.tail))
    SemigroupPresentation.con (freeDRCRels P) (pathWord a * pathWord b)
      (pathWord (pathConcat (show projF (chainLast a'.head a'.tail) b'.head by
        dsimp only [a', b']
        rw [rightRestrictPath_head, rightRestrictPath_tail, leftRestrictPath_head,
          chainLast_rightRestrictPair]
        exact projF_de_th (chainLast a.head a.tail) b.head))) := by
  intro a' b'
  set s := de (chainLast a.head a.tail) b.head
  set t := th b.head (chainLast a.head a.tail)
  have h1 : SemigroupPresentation.con (freeDRCRels P) (pathWord a * pathWord b)
      ((pathWord a * FreeSemigroup.of (chainLast a.head a.tail)) *
        (FreeSemigroup.of b.head * pathWord b)) :=
    (SemigroupPresentation.con (freeDRCRels P)).mul
      (con_pathWord_mul_last a).symm (con_first_mul_pathWord b).symm
  have h2 : SemigroupPresentation.con (freeDRCRels P)
      ((pathWord a * FreeSemigroup.of (chainLast a.head a.tail)) *
        (FreeSemigroup.of b.head * pathWord b))
      ((pathWord a * FreeSemigroup.of s) * (FreeSemigroup.of t * pathWord b)) := by
    have ha : (pathWord a * FreeSemigroup.of (chainLast a.head a.tail)) *
          (FreeSemigroup.of b.head * pathWord b) =
        pathWord a * (FreeSemigroup.of (chainLast a.head a.tail) * FreeSemigroup.of b.head) *
          pathWord b := by simp only [mul_assoc]
    have hb : (pathWord a * FreeSemigroup.of s) * (FreeSemigroup.of t * pathWord b) =
        pathWord a * (FreeSemigroup.of s * FreeSemigroup.of t) * pathWord b := by
      simp only [mul_assoc]
    rw [ha, hb]
    exact (SemigroupPresentation.con (freeDRCRels P)).mul
      ((SemigroupPresentation.con (freeDRCRels P)).mul
        ((SemigroupPresentation.con (freeDRCRels P)).refl _)
        (con_of_mul_of_de_th (chainLast a.head a.tail) b.head))
      ((SemigroupPresentation.con (freeDRCRels P)).refl _)
  have h3 : SemigroupPresentation.con (freeDRCRels P)
      ((pathWord a * FreeSemigroup.of s) * (FreeSemigroup.of t * pathWord b))
      (pathWord a' * pathWord b') :=
    (SemigroupPresentation.con (freeDRCRels P)).mul
      (con_pathWord_mul_of a _) (con_of_mul_pathWord b _)
  exact (h1.trans h2).trans h3
end PathWords

/-! ### 3. DRC-semigroup instances (`prop:SP`) and projection generation (`thm:FPMP`) -/

section DRCStructures

private lemma freeDRCOf_mul_of_paLE {P : Type u} [ProjectionAlgebra P] {p q : P}
    (hpq : paLE p q) :
    freeDRCOf q * freeDRCOf p = freeDRCOf p ∧ freeDRCOf p * freeDRCOf q = freeDRCOf p :=
  ⟨by rw [freeDRCOf_mul_de q p, (paLE_eq_de hpq).symm, freeDRCOf_mul_self],
   by rw [freeDRCOf_mul_th p q, (paLE_eq_th hpq).symm, freeDRCOf_mul_self]⟩

/-- DRC-semigroup structure on `FreeDRC P`. -/
noncomputable instance instDRCSemigroupFreeDRC {P : Type u} [ProjectionAlgebra P] :
    DRCSemigroup (FreeDRC P) where
  d := freeDRCD
  r := freeDRCR
  d_mul x := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    rw [freeDRCD_mk_pathWord]; exact freeDRCMk_eq_iff.mpr (con_first_mul_pathWord a)
  mul_r x := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    rw [freeDRCR_mk_pathWord]; exact freeDRCMk_eq_iff.mpr (con_pathWord_mul_last a)
  d_mul_eq x y := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    obtain ⟨b, rfl⟩ := exists_pathWord_eq y
    have hxy := freeDRCMk_eq_iff.mpr (con_pathWord_mul_pathWord a b)
    have hxd : freeDRCMk P (pathWord a) * freeDRCD (freeDRCMk P (pathWord b)) =
        freeDRCMk P (pathWord a * pathWord (PathCat.singleton b.head)) := by
      rw [freeDRCD_mk_pathWord]; rfl
    have hxdy := freeDRCMk_eq_iff.mpr (con_pathWord_mul_pathWord a (PathCat.singleton b.head))
    rw [← map_mul (freeDRCMk P), hxy, freeDRCD_mk_pathWord, hxd, hxdy, freeDRCD_mk_pathWord]
    rfl
  r_mul_eq x y := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    obtain ⟨b, rfl⟩ := exists_pathWord_eq y
    have hxy := freeDRCMk_eq_iff.mpr (con_pathWord_mul_pathWord a b)
    have hdy : freeDRCR (freeDRCMk P (pathWord a)) * freeDRCMk P (pathWord b) =
        freeDRCMk P (pathWord (PathCat.singleton (chainLast a.head a.tail)) * pathWord b) := by
      rw [freeDRCR_mk_pathWord]; rfl
    have hdyy := freeDRCMk_eq_iff.mpr
      (con_pathWord_mul_pathWord (PathCat.singleton (chainLast a.head a.tail)) b)
    rw [← map_mul (freeDRCMk P), hxy, freeDRCR_mk_pathWord, hdy, hdyy, freeDRCR_mk_pathWord]
    simp only [chainLast_pathConcat, leftRestrictPath_head, leftRestrictPath_tail,
      PathCat.head_singleton, PathCat.tail_singleton, chainLast_nil]
  d_mul_sandwich x y := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    obtain ⟨b, rfl⟩ := exists_pathWord_eq y
    have hxy := freeDRCMk_eq_iff.mpr (con_pathWord_mul_pathWord a b)
    have hle : paLE (rightRestrictPair (de (chainLast a.head a.tail) b.head) a.head a.tail).1
        a.head :=
      paLE_fst_rightRestrictPair (de_paLE _ _)
    obtain ⟨hl, hr⟩ := freeDRCOf_mul_of_paLE hle
    rw [← map_mul (freeDRCMk P), hxy, freeDRCD_mk_pathWord, freeDRCD_mk_pathWord]
    rw [pathConcat_head, rightRestrictPath_head, hl, hr]
  r_mul_sandwich x y := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    obtain ⟨b, rfl⟩ := exists_pathWord_eq y
    have hxy := freeDRCMk_eq_iff.mpr (con_pathWord_mul_pathWord a b)
    have hle : paLE (chainLast (th b.head (chainLast a.head a.tail))
        (leftRestrictTail (th b.head (chainLast a.head a.tail)) b.tail))
        (chainLast b.head b.tail) :=
      paLE_chainLast_leftRestrictTail (th_paLE _ _) b.tail
    obtain ⟨hl, hr⟩ := freeDRCOf_mul_of_paLE hle
    rw [← map_mul (freeDRCMk P), hxy, freeDRCR_mk_pathWord, freeDRCR_mk_pathWord]
    rw [chainLast_pathConcat, leftRestrictPath_head, leftRestrictPath_tail, hl, hr]
  r_d x := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x; rw [freeDRCD_mk_pathWord, freeDRCR_of]
  d_r x := by
    obtain ⟨a, rfl⟩ := exists_pathWord_eq x; rw [freeDRCR_mk_pathWord, freeDRCD_of]

@[simp, grind =] lemma freeDRC_d_eq {P : Type u} [ProjectionAlgebra P] (x : FreeDRC P) :
    DRCSemigroup.d x = freeDRCD x := rfl

@[simp, grind =] lemma freeDRC_r_eq {P : Type u} [ProjectionAlgebra P] (x : FreeDRC P) :
    DRCSemigroup.r x = freeDRCR x := rfl

/-- DRC-semigroup structure on `FundDRC P` induced along the surjective homomorphism
`psiMulHom P`. -/
noncomputable instance instDRCSemigroupFundDRC {P : Type u} [ProjectionAlgebra P] :
    DRCSemigroup (FundDRC P) where
  d := fundDRCD
  r := fundDRCR
  d_mul x := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    rw [← psiMulHom_freeDRCD, ← map_mul (psiMulHom P), ← freeDRC_d_eq, DRCSemigroup.d_mul]
  mul_r x := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    rw [← psiMulHom_freeDRCR, ← map_mul (psiMulHom P), ← freeDRC_r_eq, DRCSemigroup.mul_r]
  d_mul_eq x y := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    obtain ⟨v, rfl⟩ := psiMulHom_surjective P y
    rw [← map_mul (psiMulHom P), ← psiMulHom_freeDRCD, ← psiMulHom_freeDRCD,
      ← map_mul (psiMulHom P), ← psiMulHom_freeDRCD]
    simp_rw [← freeDRC_d_eq]
    rw [DRCSemigroup.d_mul_eq]
  r_mul_eq x y := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    obtain ⟨v, rfl⟩ := psiMulHom_surjective P y
    rw [← map_mul (psiMulHom P), ← psiMulHom_freeDRCR, ← psiMulHom_freeDRCR,
      ← map_mul (psiMulHom P), ← psiMulHom_freeDRCR]
    simp_rw [← freeDRC_r_eq]
    rw [DRCSemigroup.r_mul_eq]
  d_mul_sandwich x y := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    obtain ⟨v, rfl⟩ := psiMulHom_surjective P y
    rw [← map_mul (psiMulHom P), ← psiMulHom_freeDRCD, ← psiMulHom_freeDRCD,
      ← map_mul (psiMulHom P), ← map_mul (psiMulHom P)]
    simp_rw [← freeDRC_d_eq]
    rw [← DRCSemigroup.d_mul_sandwich]
  r_mul_sandwich x y := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    obtain ⟨v, rfl⟩ := psiMulHom_surjective P y
    rw [← map_mul (psiMulHom P), ← psiMulHom_freeDRCR, ← psiMulHom_freeDRCR,
      ← map_mul (psiMulHom P), ← map_mul (psiMulHom P)]
    simp_rw [← freeDRC_r_eq]
    rw [← DRCSemigroup.r_mul_sandwich]
  r_d x := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    rw [← psiMulHom_freeDRCD, ← psiMulHom_freeDRCR]
    simp_rw [← freeDRC_d_eq, ← freeDRC_r_eq]
    rw [DRCSemigroup.r_d]
  d_r x := by
    obtain ⟨u, rfl⟩ := psiMulHom_surjective P x
    rw [← psiMulHom_freeDRCR, ← psiMulHom_freeDRCD]
    simp_rw [← freeDRC_r_eq, ← freeDRC_d_eq]
    rw [DRCSemigroup.d_r]

@[simp, grind =] lemma fundDRC_d_eq {P : Type u} [ProjectionAlgebra P] (x : FundDRC P) :
    DRCSemigroup.d x = fundDRCD x := rfl

@[simp, grind =] lemma fundDRC_r_eq {P : Type u} [ProjectionAlgebra P] (x : FundDRC P) :
    DRCSemigroup.r x = fundDRCR x := rfl

/-- The canonical surjective DRC-morphism $\Psi : \mathbf{F}(P) \to \mathbb{M}(P)$. -/
noncomputable def psiDRCHom (P : Type u) [ProjectionAlgebra P] :
    DRCHom (FreeDRC P) (FundDRC P) where
  toFun := psiMulHom P
  map_mul := (psiMulHom P).map_mul'
  map_d x := psiMulHom_freeDRCD x
  map_r x := psiMulHom_freeDRCR x

@[simp, grind =] lemma psiDRCHom_apply {P : Type u} [ProjectionAlgebra P] (x : FreeDRC P) :
    psiDRCHom P x = psiMulHom P x := rfl

/-- Surjectivity of `psiDRCHom P`. -/
theorem psiDRCHom_surjective (P : Type u) [ProjectionAlgebra P] :
    Function.Surjective (psiDRCHom P) :=
  psiMulHom_surjective P

/-- A DRC-semigroup `S` is projection-generated if the subsemigroup generated by `projSet S`
equals `⊤`. -/
def IsProjGenerated (S : Type u) [DRCSemigroup S] : Prop :=
  Subsemigroup.closure (projSet S) = ⊤

lemma isProjGenerated_def (S : Type u) [DRCSemigroup S] :
    IsProjGenerated S = (Subsemigroup.closure (projSet S) = ⊤) := rfl

@[simp, grind =] lemma isProjGenerated_iff {S : Type u} [DRCSemigroup S] :
    IsProjGenerated S ↔ Subsemigroup.closure (projSet S) = ⊤ := Iff.rfl

@[simp] lemma freeDRCOf_mem_projSet {P : Type u} [ProjectionAlgebra P] (p : P) :
    freeDRCOf p ∈ projSet (FreeDRC P) := freeDRCD_of p

@[simp] lemma fundDRCOf_mem_projSet {P : Type u} [ProjectionAlgebra P] (p : P) :
    fundDRCOf p ∈ projSet (FundDRC P) := fundDRCD_of p

lemma projSet_freeDRC (P : Type u) [ProjectionAlgebra P] :
    projSet (FreeDRC P) = Set.range (freeDRCOf (P := P)) := by
  ext x; refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := exists_pathWord_eq x
    exact ⟨a.head, by rw [← freeDRCD_mk_pathWord a, ← freeDRC_d_eq, hx]⟩
  · rintro ⟨p, rfl⟩; exact freeDRCOf_mem_projSet p

lemma projSet_fundDRC (P : Type u) [ProjectionAlgebra P] :
    projSet (FundDRC P) = Set.range (fundDRCOf (P := P)) := by
  ext x; refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := exists_hatPath_eq x
    exact ⟨a.head, by rw [← fundDRCD_hatPath a, ← fundDRC_d_eq, hx]⟩
  · rintro ⟨p, rfl⟩; exact fundDRCOf_mem_projSet p

/-- `FreeDRC P` is projection-generated. -/
theorem isProjGenerated_freeDRC (P : Type u) [ProjectionAlgebra P] :
    IsProjGenerated (FreeDRC P) := by
  have hmem : ∀ x : FreeDRC P, x ∈ Subsemigroup.closure (projSet (FreeDRC P)) := by
    intro x
    induction x using freeDRC_inductionOn with | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 p =>
      rw [freeDRCMk_of]; exact Subsemigroup.subset_closure (freeDRCOf_mem_projSet p)
    | ih2 p w ihp ihw =>
      rw [map_mul (freeDRCMk P)]; exact Subsemigroup.mul_mem _ ihp ihw
  rw [isProjGenerated_iff, eq_top_iff]; exact fun x _ ↦ hmem x

/-- `FundDRC P` is projection-generated. -/
theorem isProjGenerated_fundDRC (P : Type u) [ProjectionAlgebra P] :
    IsProjGenerated (FundDRC P) := by
  have hmem : ∀ x : FundDRC P, x ∈ Subsemigroup.closure (projSet (FundDRC P)) := by
    intro x
    induction x using fundDRC_closure_induction with
    | hgen p => exact Subsemigroup.subset_closure (fundDRCOf_mem_projSet p)
    | hmul _ _ ha hb => exact Subsemigroup.mul_mem _ ha hb
  rw [isProjGenerated_iff, eq_top_iff]; exact fun x _ ↦ hmem x

/-- Injectivity of `p ↦ fundDRCOf p`. -/
theorem fundDRCOf_injective {P : Type u} [ProjectionAlgebra P] :
    Function.Injective (fundDRCOf (P := P)) := fun _ _ h ↦
  th_inj (congrArg (fun x ↦ x.val.fst) h)

/-- Injectivity of `p ↦ freeDRCOf p`. -/
theorem freeDRCOf_injective {P : Type u} [ProjectionAlgebra P] :
    Function.Injective (freeDRCOf (P := P)) := fun _ _ h ↦
  fundDRCOf_injective (by simpa [psiMulHom_of] using congrArg (psiMulHom P) h)

/-- Canonical projection-algebra isomorphism $\xi : P \xrightarrow{\sim} \mathbf{P}(\mathbf{F}(P))$
sending $p$ to $\overline{x}_p$. -/
noncomputable def freeDRCPAEquiv {P : Type u} [ProjectionAlgebra P] :
    @PAEquiv P (Proj (FreeDRC P)) _ (drcProjAlg (FreeDRC P)) :=
  let _ := drcProjAlg (FreeDRC P)
  { toFun := fun p ↦ ⟨freeDRCOf p, freeDRCD_of p⟩
    invFun := fun x ↦ (Classical.choose (exists_pathWord_eq x.1)).head
    left_inv := fun p ↦ freeDRCOf_injective (by
      dsimp only
      rw [← freeDRCD_mk_pathWord, Classical.choose_spec (exists_pathWord_eq (freeDRCOf p)),
        freeDRCD_of])
    right_inv := fun x ↦ Proj.ext (by
      dsimp only
      rw [← freeDRCD_mk_pathWord, Classical.choose_spec (exists_pathWord_eq x.1),
        ← freeDRC_d_eq, x.2])
    map_th' := fun p q ↦ Proj.ext (by
      change freeDRCOf (th p q) = freeDRCR (freeDRCOf q * freeDRCOf p)
      rw [freeDRCOf_mul_eq_de_th q p]
      exact (freeDRCR_mk_pathWord (PathCat.pair (projF_de_th q p))).symm)
    map_de' := fun p q ↦ Proj.ext (by
      change freeDRCOf (de p q) = freeDRCD (freeDRCOf p * freeDRCOf q)
      rw [freeDRCOf_mul_eq_de_th p q]
      exact (freeDRCD_mk_pathWord (PathCat.pair (projF_de_th p q))).symm) }

@[simp, grind =] lemma freeDRCPAEquiv_apply_val {P : Type u} [ProjectionAlgebra P] (p : P) :
    (freeDRCPAEquiv p).1 = freeDRCOf p := rfl

@[simp, grind =] lemma freeDRCPAEquiv_symm_of {P : Type u} [ProjectionAlgebra P] (p : P) :
    (@PAEquiv.invEquiv _ _ _ (drcProjAlg (FreeDRC P)) freeDRCPAEquiv)
      ⟨freeDRCOf p, freeDRCOf_mem_projSet p⟩ = p :=
  let _ := drcProjAlg (FreeDRC P)
  freeDRCPAEquiv.invEquiv_apply_apply p

/-- Canonical projection-algebra isomorphism $P \xrightarrow{\sim} \mathbf{P}(\mathbb{M}(P))$
sending $p$ to $\widehat{p}$. -/
noncomputable def fundDRCPAEquiv {P : Type u} [ProjectionAlgebra P] :
    @PAEquiv P (Proj (FundDRC P)) _ (drcProjAlg (FundDRC P)) :=
  let _ := drcProjAlg (FundDRC P)
  { toFun := fun p ↦ ⟨fundDRCOf p, fundDRCD_of p⟩
    invFun := fun x ↦ (Classical.choose (exists_hatPath_eq x.1)).head
    left_inv := fun p ↦ fundDRCOf_injective (by
      dsimp only
      rw [← fundDRCD_hatPath, Classical.choose_spec (exists_hatPath_eq (fundDRCOf p)),
        fundDRCD_of])
    right_inv := fun x ↦ Proj.ext (by
      dsimp only
      rw [← fundDRCD_hatPath, Classical.choose_spec (exists_hatPath_eq x.1),
        ← fundDRC_d_eq, x.2])
    map_th' := fun p q ↦ Proj.ext (by
      change fundDRCOf (th p q) = fundDRCR (fundDRCOf q * fundDRCOf p)
      have hmul : fundDRCOf q * fundDRCOf p = hatPath (PathCat.pair (projF_de_th q p)) := by
        rw [← psiMulHom_of, ← psiMulHom_of, ← map_mul (psiMulHom P), freeDRCOf_mul_eq_de_th q p]
        rfl
      rw [hmul, fundDRCR_hatPath, PathCat.head_pair, PathCat.tail_pair,
        chainLast_cons, chainLast_nil])
    map_de' := fun p q ↦ Proj.ext (by
      change fundDRCOf (de p q) = fundDRCD (fundDRCOf p * fundDRCOf q)
      have hmul : fundDRCOf p * fundDRCOf q = hatPath (PathCat.pair (projF_de_th p q)) := by
        rw [← psiMulHom_of, ← psiMulHom_of, ← map_mul (psiMulHom P), freeDRCOf_mul_eq_de_th p q]
        rfl
      rw [hmul, fundDRCD_hatPath, PathCat.head_pair]) }

@[simp, grind =] lemma fundDRCPAEquiv_apply_val {P : Type u} [ProjectionAlgebra P] (p : P) :
    (fundDRCPAEquiv p).1 = fundDRCOf p := rfl

@[simp, grind =] lemma fundDRCPAEquiv_symm_of {P : Type u} [ProjectionAlgebra P] (p : P) :
    (@PAEquiv.invEquiv _ _ _ (drcProjAlg (FundDRC P)) fundDRCPAEquiv)
      ⟨fundDRCOf p, fundDRCOf_mem_projSet p⟩ = p :=
  let _ := drcProjAlg (FundDRC P)
  fundDRCPAEquiv.invEquiv_apply_apply p

/-- Projection-algebra isomorphism $\mathbf{P}(\Psi) : \mathbf{P}(\mathbf{F}(P)) \xrightarrow{\sim}
\mathbf{P}(\mathbb{M}(P))$ induced by `psiDRCHom P`. -/
noncomputable def projFreeEquivProjFund (P : Type u) [ProjectionAlgebra P] :
    @PAEquiv (Proj (FreeDRC P)) (Proj (FundDRC P))
      (drcProjAlg (FreeDRC P)) (drcProjAlg (FundDRC P)) :=
  let _ := drcProjAlg (FreeDRC P); let _ := drcProjAlg (FundDRC P)
  { toEquiv := (freeDRCPAEquiv.toEquiv.symm).trans fundDRCPAEquiv.toEquiv
    map_th' := fun p q ↦ by
      have h1 := (freeDRCPAEquiv.invEquiv.toPAHom).map_th' p q
      have h2 := (fundDRCPAEquiv (P := P)).toPAHom.map_th'
        (freeDRCPAEquiv.invEquiv p) (freeDRCPAEquiv.invEquiv q)
      simp only [PAEquiv.toPAHom_apply] at h1 h2
      change fundDRCPAEquiv (freeDRCPAEquiv.invEquiv (th p q)) =
        th (fundDRCPAEquiv (freeDRCPAEquiv.invEquiv p))
          (fundDRCPAEquiv (freeDRCPAEquiv.invEquiv q))
      rw [h1, h2]
    map_de' := fun p q ↦ by
      have h1 := (freeDRCPAEquiv.invEquiv.toPAHom).map_de' p q
      have h2 := (fundDRCPAEquiv (P := P)).toPAHom.map_de'
        (freeDRCPAEquiv.invEquiv p) (freeDRCPAEquiv.invEquiv q)
      simp only [PAEquiv.toPAHom_apply] at h1 h2
      change fundDRCPAEquiv (freeDRCPAEquiv.invEquiv (de p q)) =
        de (fundDRCPAEquiv (freeDRCPAEquiv.invEquiv p))
          (fundDRCPAEquiv (freeDRCPAEquiv.invEquiv q))
      rw [h1, h2] }

@[simp] lemma projFreeEquivProjFund_apply {P : Type u} [ProjectionAlgebra P]
    (p : Proj (FreeDRC P)) :
    projFreeEquivProjFund P p = bPHom (psiDRCHom P) p := by
  let _ := drcProjAlg (FreeDRC P); let _ := drcProjAlg (FundDRC P)
  apply Proj.ext
  change (fundDRCPAEquiv (freeDRCPAEquiv.invEquiv p)).1 = psiMulHom P p.1
  have hp := congrArg Subtype.val (freeDRCPAEquiv.apply_invEquiv_apply p)
  rw [freeDRCPAEquiv_apply_val] at hp
  rw [fundDRCPAEquiv_apply_val, ← psiMulHom_of, hp]
end DRCStructures

/-! ### 4. Functor `freeDRCFunctor`, universal property, and coreflective adjunction -/

section Adjoint
/-- Induced DRC-morphism $\mathbf{F}(\phi) : \mathbf{F}(P) \to \mathbf{F}(Q)$. -/
noncomputable def freeDRCHom {P : Type u} {Q : Type v} [ProjectionAlgebra P] [ProjectionAlgebra Q]
    (φ : PAHom P Q) : DRCHom (FreeDRC P) (FreeDRC Q) :=
  let base : FreeDRC P →ₙ* FreeDRC Q :=
    PresentedSemigroup.lift (fun p ↦ freeDRCOf (φ p)) fun _ _ huv ↦ by
      rw [mem_freeDRCRels_iff] at huv
      cases huv with
      | r1 p => simp only [map_mul, FreeSemigroup.lift_of, freeDRCOf_mul_self]
      | r2 p q =>
        simp only [map_mul, FreeSemigroup.lift_of, φ.map_th']
        exact freeDRCOf_mul_th (φ p) (φ q)
      | r3 p q =>
        simp only [map_mul, FreeSemigroup.lift_of, φ.map_de']
        exact freeDRCOf_mul_de (φ p) (φ q)
  have hfold (x : P) (xs : List P) :
      base (freeDRCMk P ⟨x, xs⟩) = freeDRCMk Q ⟨φ x, xs.map φ⟩ := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs z ih =>
      have h1 : FreeSemigroup.mk x (xs ++ [z]) = FreeSemigroup.mk x xs * FreeSemigroup.of z := rfl
      have h2 : FreeSemigroup.mk (φ x) ((xs ++ [z]).map φ) =
          FreeSemigroup.mk (φ x) (xs.map φ) * FreeSemigroup.of (φ z) := by
        simp [List.map_append]; rfl
      rw [h1, h2, map_mul (freeDRCMk P), map_mul base, ih, map_mul (freeDRCMk Q)]
      rfl
  { toFun := base
    map_mul := base.map_mul'
    map_d := fun x ↦ by
      obtain ⟨a, rfl⟩ := exists_pathWord_eq x
      rw [freeDRC_d_eq, freeDRCD_mk_pathWord, freeDRC_d_eq]
      change base (freeDRCMk P ⟨a.head, []⟩) = freeDRCD (base (freeDRCMk P ⟨a.head, a.tail⟩))
      rw [hfold, hfold]
      exact (freeDRCD_mk_pathWord (pathCatMap φ a)).symm
    map_r := fun x ↦ by
      obtain ⟨a, rfl⟩ := exists_pathWord_eq x
      rw [freeDRC_r_eq, freeDRCR_mk_pathWord, freeDRC_r_eq]
      change base (freeDRCMk P ⟨chainLast a.head a.tail, []⟩) =
        freeDRCR (base (freeDRCMk P ⟨a.head, a.tail⟩))
      rw [hfold, hfold, List.map_nil, ← chainLast_map φ a.head a.tail]
      exact (freeDRCR_mk_pathWord (pathCatMap φ a)).symm }

@[simp, grind =] lemma freeDRCHom_of {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (φ : PAHom P Q) (p : P) :
    freeDRCHom φ (freeDRCOf p) = freeDRCOf (φ p) := rfl

lemma freeDRCHom_unique {P : Type u} {Q : Type v} [ProjectionAlgebra P] [ProjectionAlgebra Q]
    (φ : PAHom P Q) (Φ : DRCHom (FreeDRC P) (FreeDRC Q))
    (hΦ : ∀ p : P, Φ (freeDRCOf p) = freeDRCOf (φ p)) : Φ = freeDRCHom φ := by
  ext x; induction x using freeDRC_inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 p => rw [freeDRCMk_of, hΦ, freeDRCHom_of]
  | ih2 p w ihp ihw =>
    rw [map_mul (freeDRCMk P), Φ.map_mul', (freeDRCHom φ).map_mul', ihp, ihw]

@[simp] lemma freeDRCHom_id (P : Type u) [ProjectionAlgebra P] :
    freeDRCHom (PAHom.id P) = DRCHom.id (FreeDRC P) := by
  ext x; induction x using freeDRC_inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 p => rw [freeDRCMk_of, freeDRCHom_of, PAHom.id_apply, DRCHom.id_apply]
  | ih2 p w ihp ihw =>
    rw [map_mul (freeDRCMk P), (freeDRCHom _).map_mul', (DRCHom.id _).map_mul', ihp, ihw]

@[simp] lemma freeDRCHom_comp {P : Type u} {Q : Type v} {R : Type w}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] [ProjectionAlgebra R]
    (ψ : PAHom Q R) (φ : PAHom P Q) :
    freeDRCHom (ψ.comp φ) = (freeDRCHom ψ).comp (freeDRCHom φ) := by
  ext x; induction x using freeDRC_inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 p => simp [freeDRCMk_of]
  | ih2 p w ihp ihw =>
    rw [map_mul (freeDRCMk P), (freeDRCHom _).map_mul', (DRCHom.comp _ _).map_mul', ihp, ihw]

/-- The free projection-generated DRC-semigroup functor $\mathbf{F} : \mathbf{PA} \to
\mathbf{DRC}$. -/
noncomputable def freeDRCFunctor : PACat.{u} ⥤ DRCCat.{u} where
  obj P := @DRCCat.of (FreeDRC P.carrier) (@instDRCSemigroupFreeDRC P.carrier P.str)
  map f := DRCCat.ofHom (freeDRCHom f.hom)
  map_id P := DRCCat.hom_ext (freeDRCHom_id P.carrier)
  map_comp f g := DRCCat.hom_ext (freeDRCHom_comp g.hom f.hom)

lemma freeDRCFunctor_obj_carrier (P : PACat.{u}) :
    (freeDRCFunctor.obj P : Type u) = FreeDRC P := rfl

@[simp, grind =] lemma freeDRCFunctor_map_apply {P Q : PACat.{u}} (f : P ⟶ Q) (x : FreeDRC P) :
    (freeDRCFunctor.map f) x = freeDRCHom f.hom x := rfl

/-- Componentwise compatibility of `freeDRCPAEquiv` with `bPHom (freeDRCHom φ)`. -/
@[simp] lemma bPHom_freeDRCHom_freeDRCPAEquiv {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (φ : PAHom P Q) (p : P) :
    bPHom (freeDRCHom φ) (freeDRCPAEquiv p) = freeDRCPAEquiv (φ p) :=
  Proj.ext rfl

/-- Natural isomorphism $\mathrm{id}_{\mathbf{PA}} \cong \mathbf{P}\mathbf{F}$. -/
noncomputable def freeDRCUnitIso :
    𝟭 PACat.{u} ≅ freeDRCFunctor.{u} ⋙ projAlgFunctor.{u} :=
  NatIso.ofComponents (fun P ↦ PACat.isoMk (freeDRCPAEquiv (P := P.carrier))) fun _ ↦
    PACat.ext fun _ ↦ Proj.ext rfl

/-- Universal lift $\Phi : \mathbf{F}(P) \to S$ of a projection-algebra morphism
$\phi : P \to \mathbf{P}(S)$. -/
noncomputable def freeDRCLift {P : Type u} {S : Type v} [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAHom P (Proj S) _ (drcProjAlg S)) : DRCHom (FreeDRC P) S :=
  let _ := drcProjAlg S
  let base : FreeDRC P →ₙ* S :=
    PresentedSemigroup.lift (fun p ↦ (φ p).1) fun _ _ huv ↦ by
      rw [mem_freeDRCRels_iff] at huv
      cases huv with
      | r1 p => simp only [map_mul, FreeSemigroup.lift_of, Proj.mul_self]
      | r2 p q =>
        simp only [map_mul, FreeSemigroup.lift_of, φ.map_th', drcProjAlg_th, drcTheta_val]
        calc (φ p).1 * (φ q).1
            = (φ p).1 * (φ q).1 * DRCSemigroup.r ((φ p).1 * (φ q).1) :=
              (DRCSemigroup.mul_r _).symm
          _ = (φ p).1 * ((φ q).1 * DRCSemigroup.r ((φ p).1 * (φ q).1)) := mul_assoc _ _ _
          _ = (φ p).1 * DRCSemigroup.r ((φ p).1 * (φ q).1) := by rw [← (r_mul_proj (φ q).2 _).1]
      | r3 p q =>
        simp only [map_mul, FreeSemigroup.lift_of, φ.map_de', drcProjAlg_de, drcDelta_val]
        calc (φ p).1 * (φ q).1
            = DRCSemigroup.d ((φ p).1 * (φ q).1) * ((φ p).1 * (φ q).1) :=
              (DRCSemigroup.d_mul _).symm
          _ = (DRCSemigroup.d ((φ p).1 * (φ q).1) * (φ p).1) * (φ q).1 :=
              (mul_assoc _ _ _).symm
          _ = DRCSemigroup.d ((φ p).1 * (φ q).1) * (φ q).1 := by
              rw [← (d_proj_mul (φ p).2 _).2]
  have hpath (a : PathCat P) : base (freeDRCMk P (pathWord a)) =
      (a.tail.map φ).foldl (fun y (q : Proj S) ↦ y * q.1) (φ a.head).1 := by
    change FreeSemigroup.lift (fun p ↦ (φ p).1) ⟨a.head, a.tail⟩ = _
    rw [FreeSemigroup.lift_mk_eq_foldl, List.foldl_map]
  { toFun := base
    map_mul := base.map_mul'
    map_d := fun x ↦ by
      obtain ⟨a, rfl⟩ := exists_pathWord_eq x
      rw [hpath, freeDRC_d_eq, freeDRCD_mk_pathWord]
      change (φ a.head).1 =
        DRCSemigroup.d ((a.tail.map φ).foldl (fun y (q : Proj S) ↦ y * q.1) (φ a.head).1)
      exact (d_foldl_proj_of_isProjChain (φ.map_isProjChain a.chain)).symm
    map_r := fun x ↦ by
      obtain ⟨a, rfl⟩ := exists_pathWord_eq x
      rw [hpath, freeDRC_r_eq, freeDRCR_mk_pathWord]
      change (φ (chainLast a.head a.tail)).1 =
        DRCSemigroup.r ((a.tail.map φ).foldl (fun y (q : Proj S) ↦ y * q.1) (φ a.head).1)
      rw [r_foldl_proj_of_isProjChain (φ.map_isProjChain a.chain), chainLast_map] }

@[simp, grind =] lemma freeDRCLift_of {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S] (φ : @PAHom P (Proj S) _ (drcProjAlg S)) (p : P) :
    freeDRCLift φ (freeDRCOf p) = (φ p).1 := rfl

lemma freeDRCLift_unique {P : Type u} {S : Type v} [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAHom P (Proj S) _ (drcProjAlg S)) (Φ : DRCHom (FreeDRC P) S)
    (hΦ : ∀ p : P, Φ (freeDRCOf p) = (φ p).1) : Φ = freeDRCLift φ := by
  ext x
  induction x using freeDRC_inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 p => rw [freeDRCMk_of, hΦ, freeDRCLift_of]
  | ih2 p w ihp ihw =>
    rw [map_mul (freeDRCMk P), Φ.map_mul', (freeDRCLift φ).map_mul', ihp, ihw]

/-- Existence and uniqueness of the universal lift out of `FreeDRC P`. -/
theorem existsUnique_freeDRCLift {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S] (φ : @PAHom P (Proj S) _ (drcProjAlg S)) :
    ∃! Φ : DRCHom (FreeDRC P) S,
      @PAHom.comp P (Proj (FreeDRC P)) (Proj S) _ (drcProjAlg (FreeDRC P)) (drcProjAlg S)
        (bPHom Φ) (@PAEquiv.toPAHom _ _ _ (drcProjAlg (FreeDRC P)) freeDRCPAEquiv) = φ := by
  let _ := drcProjAlg (FreeDRC P); let _ := drcProjAlg S
  refine ⟨freeDRCLift φ, PAHom.ext fun p ↦ Proj.ext (freeDRCLift_of φ p), fun Φ hΦ ↦ ?_⟩
  exact freeDRCLift_unique φ Φ fun p ↦ congrArg Subtype.val (DFunLike.congr_fun hΦ p)

/-- The free-forgetful adjunction $\mathbf{F} \dashv \mathbf{P}$. -/
noncomputable def freeDRCAdjunction :
    freeDRCFunctor.{u} ⊣ projAlgFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P S ↦
        { toFun := fun Φ ↦
            @PACat.ofHom P.carrier (Proj S.carrier) P.str (drcProjAlg S.carrier)
              (@PAHom.comp P.carrier (Proj (FreeDRC P.carrier)) (Proj S.carrier) P.str
                (drcProjAlg (FreeDRC P.carrier)) (drcProjAlg S.carrier)
                (bPHom Φ.hom)
                (@PAEquiv.toPAHom _ _ _ (drcProjAlg (FreeDRC P.carrier)) freeDRCPAEquiv))
          invFun := fun φ ↦ DRCCat.ofHom (freeDRCLift φ.hom)
          left_inv := fun Φ ↦ DRCCat.hom_ext <| (freeDRCLift_unique _ Φ.hom fun _ ↦ rfl).symm
          right_inv := fun φ ↦ PACat.ext fun p ↦ Proj.ext (freeDRCLift_of φ.hom p) }
      homEquiv_naturality_left_symm := fun f g ↦ DRCCat.hom_ext <|
        (freeDRCLift_unique (f ≫ g).hom ((freeDRCLift g.hom).comp (freeDRCHom f.hom))
          fun _ ↦ rfl).symm
      homEquiv_naturality_right := fun _ _ ↦ PACat.ext fun _ ↦ Proj.ext rfl }

/-- `freeDRCFunctor` is fully faithful. -/
noncomputable def freeDRCFunctorFullyFaithful : freeDRCFunctor.{u}.FullyFaithful where
  preimage {P Q} f :=
    let _ := drcProjAlg (FreeDRC P.carrier)
    let _ := drcProjAlg (FreeDRC Q.carrier)
    @PACat.ofHom P.carrier Q.carrier P.str Q.str
      (@PAHom.comp P.carrier (Proj (FreeDRC Q.carrier)) Q.carrier P.str
        (drcProjAlg (FreeDRC Q.carrier)) Q.str
        (freeDRCPAEquiv (P := Q.carrier)).invEquiv.toPAHom
        (@PAHom.comp P.carrier (Proj (FreeDRC P.carrier)) (Proj (FreeDRC Q.carrier)) P.str
          (drcProjAlg (FreeDRC P.carrier)) (drcProjAlg (FreeDRC Q.carrier))
          (bPHom f.hom) (freeDRCPAEquiv (P := P.carrier)).toPAHom))
  map_preimage {P Q} f := by
    apply DRCCat.hom_ext
    refine (freeDRCHom_unique _ f.hom fun p ↦ ?_).symm
    let _ := drcProjAlg (FreeDRC P.carrier)
    let _ := drcProjAlg (FreeDRC Q.carrier)
    exact (congrArg Subtype.val
      (freeDRCPAEquiv.apply_invEquiv_apply (bPHom f.hom (freeDRCPAEquiv p)))).symm
  preimage_map {P Q} f := by
    apply PACat.ext; intro p
    let _ := drcProjAlg (FreeDRC P.carrier)
    let _ := drcProjAlg (FreeDRC Q.carrier)
    have h1 : (freeDRCPAEquiv (P := Q.carrier)).invEquiv
        (bPHom (freeDRCFunctor.map f).hom (freeDRCPAEquiv p)) =
        (freeDRCPAEquiv (P := Q.carrier)).invEquiv (freeDRCPAEquiv (f p)) :=
      congrArg _ (Proj.ext rfl)
    exact h1.trans (freeDRCPAEquiv.invEquiv_apply_apply (f p))

/-- `freeDRCFunctor` is full. -/
noncomputable instance instFullFreeDRCFunctor : freeDRCFunctor.{u}.Full :=
  freeDRCFunctorFullyFaithful.full

/-- `freeDRCFunctor` is faithful. -/
noncomputable instance instFaithfulFreeDRCFunctor : freeDRCFunctor.{u}.Faithful :=
  freeDRCFunctorFullyFaithful.faithful

/-- $\mathbf{PA}$ is coreflective in $\mathbf{DRC}$ via `freeDRCFunctor`. -/
noncomputable instance instCoreflectiveFreeDRCFunctor :
    CategoryTheory.Coreflective freeDRCFunctor.{u} where
  R := projAlgFunctor.{u}
  adj := freeDRCAdjunction.{u}
end Adjoint

end Papers.arxiv_2411_06633
