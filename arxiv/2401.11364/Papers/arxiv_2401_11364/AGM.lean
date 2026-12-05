module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aard Vark, Yan X Zhang, "Folding Custom
   Gates with Verifier Input", arXiv:2401.11364, https://arxiv.org/abs/2401.11364. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2401_11364.Folding
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# KZG Polynomial Commitments, Algebraic Group Model, and Algebraic Bad-Challenge Bounds

This module formalizes the Algebraic Group Model (AGM), KZG polynomial commitment scheme, and the
two core algebraic bad-challenge bounds from Appendix A (`\label{app:soundness}`,
`main.tex:581-619, 710-736, 746-754`) of Aard Vark and Yan X Zhang,
*Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`).

## Main definitions

* `Papers.arxiv_2401_11364.KZGSetup`, `Papers.arxiv_2401_11364.kzgCommit`: trusted setup
  `(g, α g, ..., α^t g)` plus auxiliary previously-seen group elements, and KZG commitment
  `∑ a_i (α^i g)` (`main.tex:600-608`).
* `Papers.arxiv_2401_11364.AGMRepr`, `Papers.arxiv_2401_11364.evalAGM`,
  `Papers.arxiv_2401_11364.kzgRepr`, `Papers.arxiv_2401_11364.IsKZGRepr`: algebraic group
  representations `[g]` in the AGM and the linear subspace of KZG-form representations
  (`main.tex:590-593, 613-618`).
* `Papers.arxiv_2401_11364.IsNontrivialLinearRelation`: a nonzero representation evaluating to
  `0` in `G` (`main.tex:752-753`).
* `Papers.arxiv_2401_11364.foldRepr`: folded degree-`d` slack AGM representation
  `v_0 + r^d v_d + ∑_{k=1}^{d-1} r^k B_k`.
* `Papers.arxiv_2401_11364.foldLhsPoly`, `Papers.arxiv_2401_11364.foldRhsPoly`: the two sides
  of Equation (A.1) (`\label{identity_r}`, `main.tex:721-725`) in `Polynomial F`.

## Main results

* `Papers.arxiv_2401_11364.nontrivialLinearRelation_of_kzg_mismatch`: opening a commitment to
  `KZG(a)` whose AGM representation differs from `[KZG(a)]` yields a nontrivial linear relation
  among the group elements (`main.tex:746-754`).
* `Papers.arxiv_2401_11364.kzg_dlog_root_bound`: for any fixed nonzero KZG representation, the
  probability over uniform secret `α ∈ F` that it evaluates to `0` is at most `t / |F|`.
* `Papers.arxiv_2401_11364.card_badCh_kzg_linear_le` and
  `Papers.arxiv_2401_11364.card_badCh_kzg_poly_le`: Case 1 bad-challenge bounds (`≤ 1` for
  linear trace folding, `≤ d` for degree-`d` slack folding).
* `Papers.arxiv_2401_11364.badCh_kzg_poly_exceeds_one_counterexample`: concrete counterexample
  showing why degree-`d` slack folding admits up to `d` (not `1`) bad challenges in Case 1
  (`main.tex:730-732`).
* `Papers.arxiv_2401_11364.eqA1_iff_satisfied_and_crossTerms` and
  `Papers.arxiv_2401_11364.card_badCh_eqA1_le`: exact equivalence of Equation (A.1) with
  satisfaction of both instances and cross-term correctness, and Case 2 bad-challenge bound `≤ d`
  (`main.tex:718-736`).
-/

public section

namespace Papers.arxiv_2401_11364

open MvPolynomial
open scoped ENNReal

/-! ### KZG Polynomial Commitment Scheme and AGM Representations -/

/-- KZG trusted setup `(g, α g, ..., α^t g)` together with any auxiliary previously-seen group
elements indexed by `Aux` (`main.tex:590-608`). -/
@[ext]
structure KZGSetup (F G : Type*) (t : ℕ) (Aux : Type*) where
  /-- Base group generator `g ∈ G`. -/
  gen : G
  /-- Secret trapdoor scalar `α ∈ F`. -/
  secret : F
  /-- Additional previously-seen group elements outside the KZG SRS. -/
  auxElems : Aux → G

/-- Univariate polynomial `∑_{i=0}^t a_i T^i` associated with a coefficient vector
`a : Fin (t + 1) → F` (`main.tex:605`). -/
noncomputable def polyOfVec {F : Type*} [Semiring F] {t : ℕ} (a : Fin (t + 1) → F) :
    Polynomial F :=
  ∑ i : Fin (t + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

/-- KZG commitment `∑_{i=0}^t a_i (α^i g)` (`main.tex:604-608`). -/
def kzgCommit {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G] {t : ℕ} {Aux : Type*}
    (setup : KZGSetup F G t Aux) (a : Fin (t + 1) → F) : G :=
  ∑ i : Fin (t + 1), a i • (setup.secret ^ (i : ℕ) • setup.gen)

/-- Additivity of `kzgCommit`. -/
theorem kzgCommit_add {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) (a b : Fin (t + 1) → F) :
    kzgCommit setup (a + b) = kzgCommit setup a + kzgCommit setup b := by
  simp only [kzgCommit, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kzgCommit`. -/
theorem kzgCommit_smul {F G : Type*} [CommSemiring F] [AddCommMonoid G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) (r : F) (a : Fin (t + 1) → F) :
    kzgCommit setup (r • a) = r • kzgCommit setup a := by
  simp only [kzgCommit, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `kzgCommit` of the zero vector is `0`. -/
@[simp]
theorem kzgCommit_zero {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) :
    kzgCommit setup 0 = 0 := by
  simp [kzgCommit]

/-- KZG commitment packaged as a deterministic `F`-linear `AdditiveHomCommitment`. -/
def kzgAdditiveHomCommitment {F G : Type*} [CommSemiring F] [AddCommMonoid G] [Module F G]
    {t : ℕ} {Aux : Type*} (setup : KZGSetup F G t Aux) :
    AdditiveHomCommitment F (Fin (t + 1) → F) PUnit G where
  commit a _ := kzgCommit setup a
  map_add a b _ _ := kzgCommit_add setup a b
  map_smul r a _ := kzgCommit_smul setup r a

/-- `kzgCommit setup a` equals `(polyOfVec a).eval setup.secret • setup.gen`. -/
theorem kzgCommit_eq_eval_smul {F G : Type*} [CommSemiring F] [AddCommMonoid G] [Module F G]
    {t : ℕ} {Aux : Type*} (setup : KZGSetup F G t Aux) (a : Fin (t + 1) → F) :
    kzgCommit setup a = (polyOfVec a).eval setup.secret • setup.gen := by
  unfold kzgCommit polyOfVec
  have heval : (∑ i : Fin (t + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).eval setup.secret =
      ∑ i : Fin (t + 1), a i * setup.secret ^ (i : ℕ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [heval, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul]

/-- Algebraic representation `[g]` in the AGM (`main.tex:590-593, 616-618`): coefficients on the
KZG SRS `(g, α g, ..., α^t g)` plus finitely supported coefficients on auxiliary group elements. -/
@[ext]
structure AGMRepr (F : Type*) (t : ℕ) (Aux : Type*) [Zero F] where
  /-- Coefficients on the KZG SRS `(g, α g, ..., α^t g)`. -/
  kzgCoeffs : Fin (t + 1) → F
  /-- Coefficients on auxiliary previously-seen group elements. -/
  auxCoeffs : Aux →₀ F

namespace AGMRepr

section RingStruct

variable {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*}

instance instZero : Zero (AGMRepr F t Aux) := ⟨⟨0, 0⟩⟩
noncomputable instance instAdd : Add (AGMRepr F t Aux) :=
  ⟨fun r₁ r₂ => ⟨r₁.kzgCoeffs + r₂.kzgCoeffs, r₁.auxCoeffs + r₂.auxCoeffs⟩⟩
noncomputable instance instNeg : Neg (AGMRepr F t Aux) :=
  ⟨fun r => ⟨-r.kzgCoeffs, -r.auxCoeffs⟩⟩
noncomputable instance instSub : Sub (AGMRepr F t Aux) :=
  ⟨fun r₁ r₂ => ⟨r₁.kzgCoeffs - r₂.kzgCoeffs, r₁.auxCoeffs - r₂.auxCoeffs⟩⟩
noncomputable instance instSMul : SMul F (AGMRepr F t Aux) :=
  ⟨fun c r => ⟨c • r.kzgCoeffs, c • r.auxCoeffs⟩⟩

/-- Zero AGM representation KZG coefficients. -/
@[simp] theorem zero_kzgCoeffs : (0 : AGMRepr F t Aux).kzgCoeffs = 0 := rfl
/-- Zero AGM representation auxiliary coefficients. -/
@[simp] theorem zero_auxCoeffs : (0 : AGMRepr F t Aux).auxCoeffs = 0 := rfl
/-- KZG coefficients of a sum of AGM representations. -/
@[simp] theorem add_kzgCoeffs (r₁ r₂ : AGMRepr F t Aux) :
    (r₁ + r₂).kzgCoeffs = r₁.kzgCoeffs + r₂.kzgCoeffs := rfl
/-- Auxiliary coefficients of a sum of AGM representations. -/
@[simp] theorem add_auxCoeffs (r₁ r₂ : AGMRepr F t Aux) :
    (r₁ + r₂).auxCoeffs = r₁.auxCoeffs + r₂.auxCoeffs := rfl
/-- KZG coefficients of a negated AGM representation. -/
@[simp] theorem neg_kzgCoeffs (r : AGMRepr F t Aux) : (-r).kzgCoeffs = -r.kzgCoeffs := rfl
/-- Auxiliary coefficients of a negated AGM representation. -/
@[simp] theorem neg_auxCoeffs (r : AGMRepr F t Aux) : (-r).auxCoeffs = -r.auxCoeffs := rfl
/-- KZG coefficients of a difference of AGM representations. -/
@[simp] theorem sub_kzgCoeffs (r₁ r₂ : AGMRepr F t Aux) :
    (r₁ - r₂).kzgCoeffs = r₁.kzgCoeffs - r₂.kzgCoeffs := rfl
/-- Auxiliary coefficients of a difference of AGM representations. -/
@[simp] theorem sub_auxCoeffs (r₁ r₂ : AGMRepr F t Aux) :
    (r₁ - r₂).auxCoeffs = r₁.auxCoeffs - r₂.auxCoeffs := rfl
/-- KZG coefficients of a scaled AGM representation. -/
@[simp] theorem smul_kzgCoeffs (c : F) (r : AGMRepr F t Aux) :
    (c • r).kzgCoeffs = c • r.kzgCoeffs := rfl
/-- Auxiliary coefficients of a scaled AGM representation. -/
@[simp] theorem smul_auxCoeffs (c : F) (r : AGMRepr F t Aux) :
    (c • r).auxCoeffs = c • r.auxCoeffs := rfl

noncomputable instance instAddCommGroup : AddCommGroup (AGMRepr F t Aux) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

noncomputable instance instModule : Module F (AGMRepr F t Aux) where
  one_smul a := by ext <;> simp
  mul_smul c₁ c₂ a := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_add, mul_add]
  add_smul c₁ c₂ a := by ext <;> simp [add_smul, add_mul]
  zero_smul a := by ext <;> simp

/-- Projections commute with finite sums. -/
theorem sum_kzgCoeffs {α : Type*} (s : Finset α) (f : α → AGMRepr F t Aux) :
    (∑ a ∈ s, f a).kzgCoeffs = ∑ a ∈ s, (f a).kzgCoeffs := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Auxiliary projections commute with finite sums. -/
theorem sum_auxCoeffs {α : Type*} (s : Finset α) (f : α → AGMRepr F t Aux) :
    (∑ a ∈ s, f a).auxCoeffs = ∑ a ∈ s, (f a).auxCoeffs := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end RingStruct

end AGMRepr

/-- Evaluate an AGM representation `[g]` to the group element it represents (`main.tex:591`). -/
def evalAGM {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {t : ℕ} {Aux : Type*}
    (setup : KZGSetup F G t Aux) (r : AGMRepr F t Aux) : G :=
  kzgCommit setup r.kzgCoeffs + r.auxCoeffs.sum (fun j c => c • setup.auxElems j)

/-- Canonical AGM representation `[KZG(a)]` of a KZG commitment (`main.tex:616-618`). -/
@[expose] def kzgRepr {F : Type*} [Zero F] {t : ℕ} {Aux : Type*}
    (a : Fin (t + 1) → F) : AGMRepr F t Aux where
  kzgCoeffs := a
  auxCoeffs := 0

/-- KZG-coefficient projection of `kzgRepr`. -/
@[simp] theorem kzgRepr_kzgCoeffs {F : Type*} [Zero F] {t : ℕ} {Aux : Type*}
    (a : Fin (t + 1) → F) : (kzgRepr (Aux := Aux) a).kzgCoeffs = a := rfl

/-- Auxiliary-coefficient projection of `kzgRepr`. -/
@[simp] theorem kzgRepr_auxCoeffs {F : Type*} [Zero F] {t : ℕ} {Aux : Type*}
    (a : Fin (t + 1) → F) : (kzgRepr (Aux := Aux) a).auxCoeffs = 0 := rfl

/-- Predicate stating that an AGM representation has the form of a KZG commitment
(`main.tex:714-717`). -/
@[expose] def IsKZGRepr {F : Type*} [Zero F] {t : ℕ} {Aux : Type*}
    (r : AGMRepr F t Aux) : Prop :=
  r.auxCoeffs = 0

/-- `IsKZGRepr r` holds iff `r` equals `kzgRepr a` for some polynomial coefficient vector `a`. -/
theorem isKZGRepr_iff {F : Type*} [Zero F] {t : ℕ} {Aux : Type*} (r : AGMRepr F t Aux) :
    IsKZGRepr r ↔ ∃ a, r = kzgRepr a := by
  constructor
  · intro h
    dsimp only [IsKZGRepr] at h
    refine ⟨r.kzgCoeffs, ?_⟩
    ext i
    · rfl
    · simp [kzgRepr, h]
  · rintro ⟨a, rfl⟩
    rfl

/-- Every canonical KZG representation satisfies `IsKZGRepr`. -/
theorem isKZGRepr_kzgRepr {F : Type*} [Zero F] {t : ℕ} {Aux : Type*} (a : Fin (t + 1) → F) :
    IsKZGRepr (kzgRepr (Aux := Aux) a) := rfl

/-- The zero AGM representation has KZG form. -/
theorem isKZGRepr_zero {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*} :
    IsKZGRepr (0 : AGMRepr F t Aux) := rfl

/-- `IsKZGRepr` is closed under addition. -/
theorem isKZGRepr_add {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*}
    {r₁ r₂ : AGMRepr F t Aux} (h₁ : IsKZGRepr r₁) (h₂ : IsKZGRepr r₂) :
    IsKZGRepr (r₁ + r₂) := by
  dsimp only [IsKZGRepr] at h₁ h₂ ⊢
  simp [h₁, h₂]

/-- `IsKZGRepr` is closed under scalar multiplication. -/
theorem isKZGRepr_smul {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*}
    (c : F) {r : AGMRepr F t Aux} (h : IsKZGRepr r) :
    IsKZGRepr (c • r) := by
  dsimp only [IsKZGRepr] at h ⊢
  simp [h]

/-- Evaluating `kzgRepr a` yields `kzgCommit setup a`. -/
theorem evalAGM_kzgRepr {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) (a : Fin (t + 1) → F) :
    evalAGM setup (kzgRepr a) = kzgCommit setup a := by
  simp [evalAGM, kzgRepr]

/-- `evalAGM` is additive in the AGM representation. -/
theorem evalAGM_add {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) (r₁ r₂ : AGMRepr F t Aux) :
    evalAGM setup (r₁ + r₂) = evalAGM setup r₁ + evalAGM setup r₂ := by
  simp only [evalAGM, AGMRepr.add_kzgCoeffs, AGMRepr.add_auxCoeffs, kzgCommit_add]
  have hsum : (r₁.auxCoeffs + r₂.auxCoeffs).sum (fun j c => c • setup.auxElems j) =
      r₁.auxCoeffs.sum (fun j c => c • setup.auxElems j) +
        r₂.auxCoeffs.sum (fun j c => c • setup.auxElems j) :=
    Finsupp.sum_add_index' (fun _ => zero_smul F _) (fun _ _ _ => add_smul _ _ _)
  rw [hsum]
  abel

/-- `evalAGM` is `F`-homogeneous in the AGM representation. -/
theorem evalAGM_smul {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) (c : F) (r : AGMRepr F t Aux) :
    evalAGM setup (c • r) = c • evalAGM setup r := by
  simp only [evalAGM, AGMRepr.smul_kzgCoeffs, AGMRepr.smul_auxCoeffs, kzgCommit_smul, smul_add]
  congr 1
  have hsum : (c • r.auxCoeffs).sum (fun j a => a • setup.auxElems j) =
      r.auxCoeffs.sum (fun j a => (c * a) • setup.auxElems j) :=
    Finsupp.sum_smul_index' (fun _ => zero_smul F _)
  rw [hsum, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul]

/-- `evalAGM` preserves subtraction. -/
theorem evalAGM_sub {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {t : ℕ}
    {Aux : Type*} (setup : KZGSetup F G t Aux) (r₁ r₂ : AGMRepr F t Aux) :
    evalAGM setup (r₁ - r₂) = evalAGM setup r₁ - evalAGM setup r₂ := by
  have hsub : r₁ - r₂ = r₁ + (-1 : F) • r₂ := by
    ext i <;> simp [sub_eq_add_neg]
  rw [hsub, evalAGM_add, evalAGM_smul, neg_one_smul, sub_eq_add_neg]

/-- A nontrivial linear relation among the group elements of `setup` (`main.tex:752-753`):
a nonzero AGM representation that evaluates to `0 ∈ G`. -/
@[expose] def IsNontrivialLinearRelation {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G]
    {t : ℕ} {Aux : Type*} (setup : KZGSetup F G t Aux) (v : AGMRepr F t Aux) : Prop :=
  v ≠ 0 ∧ evalAGM setup v = 0

/-- **AGM KZG binding reduction (`main.tex:746-754`)**: if the prover opens an AGM representation
`r` to `kzgCommit setup a` while `r ≠ kzgRepr a`, then `r - kzgRepr a` is a nontrivial linear
relation among the setup group elements. -/
theorem nontrivialLinearRelation_of_kzg_mismatch {F G : Type*} [CommRing F] [AddCommGroup G]
    [Module F G] {t : ℕ} {Aux : Type*} (setup : KZGSetup F G t Aux)
    {r : AGMRepr F t Aux} {a : Fin (t + 1) → F}
    (heval : evalAGM setup r = kzgCommit setup a) (hne : r ≠ kzgRepr a) :
    IsNontrivialLinearRelation setup (r - kzgRepr a) := by
  refine ⟨sub_ne_zero.mpr hne, ?_⟩
  rw [evalAGM_sub, evalAGM_kzgRepr, heval, sub_self]

/-- **KZG `t`-DLog root bound**: for any fixed nonzero representation `v : AGMRepr F t Empty`
and torsion-free generator `gen : G` (`∀ c : F, c • gen = 0 → c = 0`), the probability over a
uniformly random trapdoor `α ∈ F` that `evalAGM ⟨gen, α, Empty.elim⟩ v = 0` is at most
`t / |F|`. -/
theorem kzg_dlog_root_bound {F G : Type*} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] {t : ℕ} (gen : G)
    (hfree : ∀ c : F, c • gen = 0 → c = 0)
    {v : AGMRepr F t Empty} (hv : v ≠ 0) :
    (Cslib.Probability.PMF.uniformOfFintype F).toOuterMeasure
      {α : F | evalAGM ⟨gen, α, Empty.elim⟩ v = 0} ≤
      (t : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let P : Polynomial F := polyOfVec v.kzgCoeffs
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hv
    ext i
    · have hc := congrArg (fun q : Polynomial F => q.coeff (i : ℕ)) h0
      simp only [P, polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro j _ hji
        simp [Fin.val_ne_of_ne hji.symm]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    · exact Empty.elim i
  have hP_deg : P.natDegree ≤ t := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (v.kzgCoeffs i) (i : ℕ)).trans
      (Nat.lt_succ_iff.mp i.isLt)
  have hsub : Finset.univ.filter (fun α : F => evalAGM ⟨gen, α, Empty.elim⟩ v = 0) ⊆
      P.roots.toFinset := by
    intro α hα
    have hev : evalAGM ⟨gen, α, Empty.elim⟩ v = 0 := (Finset.mem_filter.mp hα).2
    have haux0 : v.auxCoeffs = 0 := by ext x; exact Empty.elim x
    rw [evalAGM, haux0, Finsupp.sum_zero_index, add_zero, kzgCommit_eq_eval_smul] at hev
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hfree _ hev))
  have hcard : (Finset.univ.filter (fun α : F => evalAGM ⟨gen, α, Empty.elim⟩ v = 0)).card ≤ t :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  exact mul_le_mul' (Nat.cast_le.mpr hcard) le_rfl

/-! ### Case 1 Algebraic Bad-Challenge Bounds (KZG Form, `main.tex:730-732`) -/

/-- Folded degree-`d` slack AGM representation
`v₀ + r^d • v_d + ∑_{k=1}^{d-1} r^k • B_k` (matching Protocol 3.1 step 5, `main.tex:249`). -/
noncomputable def foldRepr {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*}
    (d : ℕ) (v₀ v_d : AGMRepr F t Aux) (B : ℕ → AGMRepr F t Aux) (r : F) :
    AGMRepr F t Aux :=
  v₀ + r ^ d • v_d + ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k • B k

/-- KZG-coefficient formula for `foldRepr`. -/
@[simp]
theorem foldRepr_kzgCoeffs {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*}
    (d : ℕ) (v₀ v_d : AGMRepr F t Aux) (B : ℕ → AGMRepr F t Aux) (r : F) (i : Fin (t + 1)) :
    (foldRepr d v₀ v_d B r).kzgCoeffs i =
      v₀.kzgCoeffs i + r ^ d * v_d.kzgCoeffs i +
        ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k * (B k).kzgCoeffs i := by
  simp only [foldRepr, AGMRepr.add_kzgCoeffs, AGMRepr.smul_kzgCoeffs, AGMRepr.sum_kzgCoeffs,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Auxiliary-coefficient formula for `foldRepr`. -/
@[simp]
theorem foldRepr_auxCoeffs {F : Type*} [CommRing F] {t : ℕ} {Aux : Type*}
    (d : ℕ) (v₀ v_d : AGMRepr F t Aux) (B : ℕ → AGMRepr F t Aux) (r : F) (a : Aux) :
    (foldRepr d v₀ v_d B r).auxCoeffs a =
      v₀.auxCoeffs a + r ^ d * v_d.auxCoeffs a +
        ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k * (B k).auxCoeffs a := by
  rw [foldRepr, AGMRepr.add_auxCoeffs, AGMRepr.add_auxCoeffs, AGMRepr.smul_auxCoeffs,
    AGMRepr.sum_auxCoeffs, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  rw [← Finsupp.applyAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [AGMRepr.smul_auxCoeffs]

/-- Helper: any finite set of field roots of a nonzero polynomial of degree at most `d` has
cardinality at most `d`. -/
private lemma card_finset_eval_eq_zero_le {F : Type*} [Field F]
    {P : Polynomial F} (hP : P ≠ 0) {d : ℕ} (hdeg : P.natDegree ≤ d)
    (R : Finset F) (hR : ∀ r ∈ R, P.eval r = 0) : R.card ≤ d := by
  classical
  have hsub : R ⊆ P.roots.toFinset := fun r hr =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hR r hr))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

/-- **Case 1 (linear trace commitments, `main.tex:730-732`)**: over any field `F`, if `r₁` and
`r₂` are not both in KZG form, then any finite set of challenges `r ∈ F` for which `r₁ + r • r₂`
has KZG form has cardinality at most `1`. -/
theorem card_badCh_kzg_linear_le {F : Type*} [Field F]
    {t : ℕ} {Aux : Type*} {r₁ r₂ : AGMRepr F t Aux}
    (hfail : ¬ (IsKZGRepr r₁ ∧ IsKZGRepr r₂))
    (R : Finset F) (hR : ∀ r ∈ R, IsKZGRepr (r₁ + r • r₂)) :
    R.card ≤ 1 := by
  have hex : ∃ a : Aux, r₁.auxCoeffs a ≠ 0 ∨ r₂.auxCoeffs a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfail
    exact ⟨Finsupp.ext fun a => (hall a).1, Finsupp.ext fun a => (hall a).2⟩
  obtain ⟨a, ha⟩ := hex
  let P : Polynomial F :=
    Polynomial.C (r₁.auxCoeffs a) + Polynomial.C (r₂.auxCoeffs a) * Polynomial.X ^ 1
  have hP_ne : P ≠ 0 := by
    intro h0
    rcases ha with h1 | h2
    · have hc : r₁.auxCoeffs a = 0 := by
        simpa [P] using congrArg (fun q : Polynomial F => q.coeff 0) h0
      exact h1 hc
    · have hc : r₂.auxCoeffs a = 0 := by
        simpa [P] using congrArg (fun q : Polynomial F => q.coeff 1) h0
      exact h2 hc
  have hP_deg : P.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_C_mul_X_pow_le (r₂.auxCoeffs a) 1
  refine card_finset_eval_eq_zero_le hP_ne hP_deg R fun r hr => ?_
  have hkz : (r₁ + r • r₂).auxCoeffs = 0 := hR r hr
  have hva := congrArg (fun f : Aux →₀ F => f a) hkz
  simp only [AGMRepr.add_auxCoeffs, AGMRepr.smul_auxCoeffs, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hva
  dsimp only [P]
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_one, mul_comm]
  exact hva

/-- **Case 1 (degree-`d` slack commitments, repaired from `main.tex:730-732`)**: over any field `F`
and `1 ≤ d`, if not all of `v₀, v_d, B_1, ..., B_{d-1}` have KZG form, then any finite set of
challenges `r ∈ F` for which `foldRepr d v₀ v_d B r` has KZG form has cardinality at most `d`. -/
theorem card_badCh_kzg_poly_le {F : Type*} [Field F]
    {t : ℕ} {Aux : Type*} {d : ℕ} (hd : 1 ≤ d)
    {v₀ v_d : AGMRepr F t Aux} {B : ℕ → AGMRepr F t Aux}
    (hfail : ¬ (IsKZGRepr v₀ ∧ IsKZGRepr v_d ∧ ∀ k ∈ Finset.Icc 1 (d - 1), IsKZGRepr (B k)))
    (R : Finset F) (hR : ∀ r ∈ R, IsKZGRepr (foldRepr d v₀ v_d B r)) :
    R.card ≤ d := by
  have hex : ∃ a : Aux,
      v₀.auxCoeffs a ≠ 0 ∨ v_d.auxCoeffs a ≠ 0 ∨
        ∃ k ∈ Finset.Icc 1 (d - 1), (B k).auxCoeffs a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfail
    refine ⟨Finsupp.ext fun a => (hall a).1, Finsupp.ext fun a => (hall a).2.1,
      fun k hk => Finsupp.ext fun a => (hall a).2.2 k hk⟩
  obtain ⟨a, ha⟩ := hex
  let P : Polynomial F :=
    Polynomial.C (v₀.auxCoeffs a) + Polynomial.C (v_d.auxCoeffs a) * Polynomial.X ^ d +
      ∑ k ∈ Finset.Icc 1 (d - 1), Polynomial.C ((B k).auxCoeffs a) * Polynomial.X ^ k
  have hP_ne : P ≠ 0 := by
    intro h0
    rcases ha with h0a | hda | ⟨k, hk, hka⟩
    · have hc := congrArg (fun q : Polynomial F => q.coeff 0) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_zero, ↓reduceIte,
        show (0 : ℕ) ≠ d by omega] at hc
      have hsum0 : ∑ i ∈ Finset.Icc 1 (d - 1),
          (if (0 : ℕ) = i then (B i).auxCoeffs a else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        simp [show (0 : ℕ) ≠ i by omega]
      rw [hsum0, add_zero, add_zero] at hc
      exact h0a hc
    · have hc := congrArg (fun q : Polynomial F => q.coeff d) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_zero, ↓reduceIte,
        show d ≠ 0 by omega] at hc
      have hsum0 : ∑ i ∈ Finset.Icc 1 (d - 1),
          (if d = i then (B i).auxCoeffs a else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hile : i ≤ d - 1 := (Finset.mem_Icc.mp hi).2
        simp [show d ≠ i by omega]
      rw [hsum0, zero_add, add_zero] at hc
      exact hda hc
    · have hc := congrArg (fun q : Polynomial F => q.coeff k) h0
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkle : k ≤ d - 1 := (Finset.mem_Icc.mp hk).2
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_zero, show k ≠ 0 by omega,
        show k ≠ d by omega, ↓reduceIte, zero_add] at hc
      rw [Finset.sum_eq_single k] at hc
      · simp only [↓reduceIte] at hc
        exact hka hc
      · intro i _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hk hnot
  have hP_deg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_C_mul_X_pow_le _ d
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      have hkle : k ≤ d - 1 := (Finset.mem_Icc.mp hk).2
      exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (by omega)
  refine card_finset_eval_eq_zero_le hP_ne hP_deg R fun r hr => ?_
  have hkz : (foldRepr d v₀ v_d B r).auxCoeffs = 0 := hR r hr
  have hva := congrArg (fun f : Aux →₀ F => f a) hkz
  rw [foldRepr_auxCoeffs, Finsupp.coe_zero, Pi.zero_apply] at hva
  have hPeval : P.eval r =
      v₀.auxCoeffs a + r ^ d * v_d.auxCoeffs a +
        ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k * (B k).auxCoeffs a := by
    have hsum : (∑ k ∈ Finset.Icc 1 (d - 1),
          Polynomial.C ((B k).auxCoeffs a) * Polynomial.X ^ k).eval r =
        ∑ k ∈ Finset.Icc 1 (d - 1), r ^ k * (B k).auxCoeffs a := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm ((v_d.auxCoeffs a)),
      hsum]
  rw [hPeval]
  exact hva

/-- **Counterexample to the literal `≤ 1` bound in Case 1 (`main.tex:730-732`)**: for degree `d = 2`
over `F = ZMod 5` with an auxiliary group element (`Aux = Unit`), folding `v₀ = h` and `v₂ = -h`
(with `B₁ = 0`) produces `foldRepr 2 v₀ v₂ B r = (1 - r^2) • h`, which has KZG form for TWO
distinct challenges `r = 1` and `r = 4` (`2 > 1`), whereas the degree bound `2 ≤ d` still holds. -/
theorem badCh_kzg_poly_exceeds_one_counterexample :
    ∃ (v₀ v₂ : AGMRepr (ZMod 5) 0 Unit) (B : ℕ → AGMRepr (ZMod 5) 0 Unit)
      (S : Finset (ZMod 5)),
      ¬ (IsKZGRepr v₀ ∧ IsKZGRepr v₂ ∧ ∀ k ∈ Finset.Icc 1 (2 - 1), IsKZGRepr (B k)) ∧
      (∀ r ∈ S, IsKZGRepr (foldRepr 2 v₀ v₂ B r)) ∧
      1 < S.card := by
  let v₀ : AGMRepr (ZMod 5) 0 Unit := ⟨0, Finsupp.single () (1 : ZMod 5)⟩
  let v₂ : AGMRepr (ZMod 5) 0 Unit := ⟨0, Finsupp.single () (-1 : ZMod 5)⟩
  let B : ℕ → AGMRepr (ZMod 5) 0 Unit := fun _ => 0
  refine ⟨v₀, v₂, B, {1, 4}, ?_, ?_, by decide⟩
  · intro h
    have h0 : (1 : ZMod 5) = 0 := by
      have := congrArg (fun f : Unit →₀ ZMod 5 => f ()) h.1
      simpa [v₀] using this
    revert h0; decide
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · ext
      simp [foldRepr, v₀, v₂, B]
    · ext
      have h4 : (1 : ZMod 5) + (4 : ZMod 5) ^ 2 * (-1 : ZMod 5) = 0 := by decide
      simpa [foldRepr, v₀, v₂, B] using h4

/-! ### Case 2 Algebraic Bad-Challenge Bounds (Equation (A.1), `main.tex:718-736`) -/

section EqA1

variable {F ι₀ ι₁ ιR κ : Type*} [CommRing F]

/-- Left-hand side of Equation (A.1) (`\label{identity_r}`, `main.tex:723`) as a polynomial in `r`:
`f_j^{homog}(u₁ + r u₂, T₁ + r T₂, R₁ + r R₂)`. -/
noncomputable def foldLhsPoly (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (j : κ) : Polynomial F :=
  aeval (R := F)
    (fun x => Polynomial.C (Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn) x) +
      Polynomial.C (Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn) x) * Polynomial.X)
    (homogenize (S.deg j) (S.polys j))

/-- Right-hand side of Equation (A.1) (`\label{identity_r}`, `main.tex:723`) as a polynomial in `r`:
`E₁_j + r^{d_j} E₂_j + ∑_{k=1}^{d_j - 1} r^k B_{j, k}`. -/
noncomputable def foldRhsPoly (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (B : κ → ℕ → F) (j : κ) : Polynomial F :=
  Polynomial.C (I₁.slack j) + Polynomial.C (I₂.slack j) * Polynomial.X ^ S.deg j +
    ∑ k ∈ Finset.Icc 1 (S.deg j - 1), Polynomial.C (B j k) * Polynomial.X ^ k

/-- Evaluating `foldLhsPoly` at `r` equals evaluating `f_j^{homog}` at the folded instance. -/
theorem eval_foldLhsPoly (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (j : κ) (r : F) :
    (foldLhsPoly S I₁ I₂ j).eval r =
      eval (Option.elim' (I₁.u + r * I₂.u)
        (cgviAssign (I₁.t₀ + r • I₂.t₀) (I₁.t₁ + r • I₂.t₁) (I₁.verifIn + r • I₂.verifIn)))
        (homogenize (S.deg j) (S.polys j)) := by
  have h1 : (Polynomial.evalRingHom r).comp
      (aeval (R := F)
        (fun x => Polynomial.C (Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn) x) +
          Polynomial.C (Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn) x) *
            Polynomial.X)).toRingHom =
      eval (Option.elim' (I₁.u + r * I₂.u)
        (cgviAssign (I₁.t₀ + r • I₂.t₀) (I₁.t₁ + r • I₂.t₁) (I₁.verifIn + r • I₂.verifIn))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        Polynomial.coe_evalRingHom, Polynomial.algebraMap_eq, Polynomial.eval_C, eval_C]
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, eval_X, mul_comm]
      cases x with
      | none => rfl
      | some y =>
        exact (cgviAssign_add_smul I₁.t₀ I₂.t₀ I₁.t₁ I₂.t₁ I₁.verifIn I₂.verifIn r y).symm
  exact RingHom.congr_fun h1 (homogenize (S.deg j) (S.polys j))

/-- Evaluating `foldRhsPoly` at `r` equals the folded slack coordinate. -/
theorem eval_foldRhsPoly (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (B : κ → ℕ → F) (j : κ) (r : F) :
    (foldRhsPoly S I₁ I₂ B j).eval r =
      I₁.slack j + r ^ S.deg j * I₂.slack j +
        ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k * B j k := by
  have hsum : (∑ k ∈ Finset.Icc 1 (S.deg j - 1),
        Polynomial.C (B j k) * Polynomial.X ^ k).eval r =
      ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k * B j k := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  dsimp only [foldRhsPoly]
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm (I₂.slack j), hsum]

/-- **Equivalence of Equation (A.1) (`\label{identity_r}`, `main.tex:718-725`)**:
`foldLhsPoly = foldRhsPoly` as polynomials in `r` iff both `I₁` and `I₂` satisfy constraint `j`
and every cross term `B j k` (`1 ≤ k ≤ d_j - 1`) equals `S.crossTermEval I₁ I₂ j k`. -/
theorem eqA1_iff_satisfied_and_crossTerms (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (B : κ → ℕ → F) (j : κ) :
    foldLhsPoly S I₁ I₂ j = foldRhsPoly S I₁ I₂ B j ↔
      (eval (Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn))
          (homogenize (S.deg j) (S.polys j)) = I₁.slack j) ∧
      (eval (Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn))
          (homogenize (S.deg j) (S.polys j)) = I₂.slack j) ∧
      (∀ k ∈ Finset.Icc 1 (S.deg j - 1), B j k = S.crossTermEval I₁ I₂ j k) := by
  have hlhs := aeval_add_X_mul_eq_crossTerm_sum (S.deg_pos j)
    (isHomogeneous_homogenize (S.deg j) (S.polys j))
    (Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn))
    (Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn))
  change _ = _ ↔ _
  rw [foldLhsPoly, hlhs]
  have hd : 1 ≤ S.deg j := S.deg_pos j
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun q : Polynomial F => q.coeff 0) heq
      simp only [foldRhsPoly, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff, ↓reduceIte,
        show (0 : ℕ) ≠ S.deg j by omega] at h0
      have hs (g : ℕ → F) :
          ∑ i ∈ Finset.Icc 1 (S.deg j - 1), (if (0 : ℕ) = i then g i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          simp [show (0 : ℕ) ≠ i by omega]
      rw [hs, hs, add_zero, add_zero, add_zero, add_zero] at h0
      exact h0
    · have hdj := congrArg (fun q : Polynomial F => q.coeff (S.deg j)) heq
      simp only [foldRhsPoly, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff, ↓reduceIte,
        show S.deg j ≠ 0 by omega] at hdj
      have hs (g : ℕ → F) :
          ∑ i ∈ Finset.Icc 1 (S.deg j - 1), (if S.deg j = i then g i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hile : i ≤ S.deg j - 1 := (Finset.mem_Icc.mp hi).2
          simp [show S.deg j ≠ i by omega]
      rw [hs, hs, zero_add, zero_add, add_zero, add_zero] at hdj
      exact hdj
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkle : k ≤ S.deg j - 1 := (Finset.mem_Icc.mp hk).2
      have hck := congrArg (fun q : Polynomial F => q.coeff k) heq
      simp only [foldRhsPoly, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff, show k ≠ 0 by omega,
        show k ≠ S.deg j by omega, ↓reduceIte, zero_add] at hck
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hck
      · rw [CGVISystem.crossTermEval_eq]
        simpa using hck.symm
      · intro i _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hk hnot
      · intro i _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hk hnot
  · rintro ⟨h1, h2, hB⟩
    rw [foldRhsPoly, h1, h2]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hB k hk, CGVISystem.crossTermEval_eq]

/-- Degree of `foldLhsPoly - foldRhsPoly` is at most `S.deg j`. -/
theorem natDegree_foldLhsPoly_sub_foldRhsPoly_le (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (B : κ → ℕ → F) (j : κ) :
    (foldLhsPoly S I₁ I₂ j - foldRhsPoly S I₁ I₂ B j).natDegree ≤ S.deg j := by
  have hd : 1 ≤ S.deg j := S.deg_pos j
  have h1 : (foldLhsPoly S I₁ I₂ j).natDegree ≤ S.deg j := by
    rw [foldLhsPoly, aeval_add_X_mul_eq_map_shiftPoly]
    exact Polynomial.natDegree_map_le.trans
      (natDegree_shiftPoly_le (isHomogeneous_homogenize (S.deg j) (S.polys j)))
  have h2 : (foldRhsPoly S I₁ I₂ B j).natDegree ≤ S.deg j := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_C_mul_X_pow_le _ (S.deg j)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      have hkle : k ≤ S.deg j - 1 := (Finset.mem_Icc.mp hk).2
      exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (by omega)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)

end EqA1

/-- **Case 2 bad-challenge bound (`main.tex:734-736`)**: over any field `F`, if Equation (A.1)
does not hold identically as polynomials in `r` for constraint `j`, then any finite set of
challenges `r ∈ F` where both sides agree has cardinality at most `S.deg j`. -/
theorem card_badCh_eqA1_le {F : Type*} [Field F]
    {ι₀ ι₁ ιR κ : Type*} (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (B : κ → ℕ → F) {j : κ}
    (hne : foldLhsPoly S I₁ I₂ j ≠ foldRhsPoly S I₁ I₂ B j)
    (R : Finset F)
    (hR : ∀ r ∈ R, (foldLhsPoly S I₁ I₂ j).eval r = (foldRhsPoly S I₁ I₂ B j).eval r) :
    R.card ≤ S.deg j := by
  refine card_finset_eval_eq_zero_le (sub_ne_zero.mpr hne)
    (natDegree_foldLhsPoly_sub_foldRhsPoly_le S I₁ I₂ B j) R fun r hr => ?_
  rw [Polynomial.eval_sub, sub_eq_zero]
  exact hR r hr

end Papers.arxiv_2401_11364
