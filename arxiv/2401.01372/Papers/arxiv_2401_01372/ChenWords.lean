module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ChenRational
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Infinite-Alphabet Shuffle Algebra, Distinct-Variable Words, and Disjoint Chen Products

This module formalizes the infinite-alphabet word shuffle algebra $(\mathbb{Q} W, \sha)$, the
distinct-variable word subspace $\mathbb{Q} W_1$, the canonical linear isomorphism
$\phi : \mathbb{Q} F^{\mathrm{Ch}} \xrightarrow{\sim} \mathbb{Q} W_1$, the disjoint-variable
Chen fraction multiplication law, the self-product counterexample of Remark 4.3, and the
compatibility of word deconcatenation with the shuffle product from `arXiv:2401.01372`
(Subsections 3.1, 3.3, and 4.1), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01372.InfWord`, `Papers.arxiv_2401_01372.infListShuffle`,
  `Papers.arxiv_2401_01372.infWordShuffleList`,
  `Papers.arxiv_2401_01372.InfWordShuffleAlgebra`:
  words in $\{x_i\}_{i \ge 0}$ and the commutative $\mathbb{Q}$-algebra $(\mathbb{Q} W, \sha)$.
- `Papers.arxiv_2401_01372.wordOfChenIdx`, `Papers.arxiv_2401_01372.IsDistinctVarWord`,
  `Papers.arxiv_2401_01372.DistinctWordSpace`, `Papers.arxiv_2401_01372.distinctWordBasis`,
  `Papers.arxiv_2401_01372.phiLinearEquiv`:
  distinct-variable words $W_1$, subspace $\mathbb{Q} W_1$, and bijection $\phi$.
- `Papers.arxiv_2401_01372.chenEval_mul_eq_shuffle`,
  `Papers.arxiv_2401_01372.chenEval_mul_mem_chenFractionSpace`,
  `Papers.arxiv_2401_01372.phiLinearEquiv_mul_of_disjoint`,
  `Papers.arxiv_2401_01372.chenEval_mul_support_varFinset_weight`:
  disjoint-variable Chen fraction product law and support preservation.
- `Papers.arxiv_2401_01372.phiLinearEquiv_mul_self_ne_shuffle`:
  counterexample showing $\phi$ is not an unconditional algebra homomorphism.
- `Papers.arxiv_2401_01372.infListDeconcat`, `Papers.arxiv_2401_01372.infWordDeconcat`,
  `Papers.arxiv_2401_01372.infWordDeconcat_mul`,
  `Papers.arxiv_2401_01372.infWordDeconcat_unitExp`:
  word deconcatenation coproduct and multiplicativity with respect to the shuffle product.

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 3.1 (`L843–858`), Subsection 3.3 (`L1081–1084`), and
  Subsection 4.1 (`L1175–1222`):
  - Shuffle algebra $(\mathbb{Q} W, \sha)$ (`L1175`): `InfWord`, `infListShuffle`,
    `infWordShuffleList`, `InfWordShuffleAlgebra`.
  - Distinct-variable subspace $\mathbb{Q} W_1$ and bijection $\phi$ (`L1175–1213`):
    `wordOfChenIdx`, `IsDistinctVarWord`, `DistinctWordSpace`, `distinctWordBasis`,
    `phiLinearEquiv`, `distinctWord_mul_mem`, `chenEval_mul_eq_shuffle`.
  - Non-multiplicativity remark (`L1215–1222`): `phiLinearEquiv_mul_self_ne_shuffle`.
  - Shuffle-deconcatenation compatibility (`L1083`): `infListDeconcat`, `infWordDeconcat`,
    `infWordDeconcat_mul`, `infWordDeconcat_unitExp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01372

open scoped TensorProduct

/-! ### Part 1: Infinite-Alphabet Word Shuffle Algebra $(\mathbb{Q} W, \sha)$ -/

/-- Words in the infinite alphabet $\mathcal{A} = \{x_i\}_{i \ge 0}$, where `0` represents $x_0$
and `i.val` for `i : ℕ+` represents $x_i$. -/
abbrev InfWord : Type := FreeMonoid ℕ

/-- Recursive list-level shuffle product on lists of letter indices, returning all interleavings
with multiplicities. -/
def infListShuffle : List ℕ → List ℕ → List (List ℕ)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (infListShuffle u (b :: v)).map (a :: ·) ++ (infListShuffle (a :: u) v).map (b :: ·)

@[simp]
theorem infListShuffle_nil_left (v : List ℕ) : infListShuffle [] v = [v] := by
  unfold infListShuffle; rfl

@[simp]
theorem infListShuffle_nil_right (u : List ℕ) : infListShuffle u [] = [u] := by
  cases u <;> (unfold infListShuffle; rfl)

@[simp]
theorem infListShuffle_cons_cons (a b : ℕ) (u v : List ℕ) :
    infListShuffle (a :: u) (b :: v) =
      (infListShuffle u (b :: v)).map (a :: ·) ++ (infListShuffle (a :: u) v).map (b :: ·) := by
  conv_lhs => unfold infListShuffle

/-- Commutativity of `infListShuffle` up to list permutation. -/
theorem infListShuffle_perm_comm (u v : List ℕ) :
    List.Perm (infListShuffle u v) (infListShuffle v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [infListShuffle_cons_cons, infListShuffle_cons_cons]
      exact (List.perm_append_comm).trans
        ((ihv.map (b :: ·)).append ((ihu (b :: v)).map (a :: ·)))

/-- Every word in `infListShuffle u v` is a permutation of `u ++ v`. -/
theorem perm_append_of_mem_infListShuffle {u v w : List ℕ} (hw : w ∈ infListShuffle u v) :
    List.Perm w (u ++ v) := by
  induction u generalizing v w with
  | nil =>
    simp only [infListShuffle_nil_left, List.mem_singleton] at hw
    subst hw
    simp
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      simp only [infListShuffle_nil_right, List.mem_singleton] at hw
      subst hw
      simp
    | cons b v ihv =>
      simp only [infListShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · exact (ihu hw').cons a
      · exact ((ihv hw').cons b).trans (List.perm_middle.symm)

/-- Every word in `infListShuffle u v` has length `u.length + v.length`. -/
theorem length_eq_of_mem_infListShuffle {u v w : List ℕ} (hw : w ∈ infListShuffle u v) :
    w.length = u.length + v.length := by
  simpa [List.length_append] using (perm_append_of_mem_infListShuffle hw).length_eq

/-- Word-level shuffle of two words in `InfWord` as a list with multiplicities. -/
def infWordShuffleList (u v : InfWord) : List InfWord :=
  (infListShuffle u.toList v.toList).map FreeMonoid.ofList

theorem infWordShuffleList_def (u v : InfWord) :
    infWordShuffleList u v = (infListShuffle u.toList v.toList).map FreeMonoid.ofList := by
  rfl

@[simp]
theorem infWordShuffleList_one_left (v : InfWord) : infWordShuffleList 1 v = [v] := by
  simp [infWordShuffleList]

@[simp]
theorem infWordShuffleList_one_right (u : InfWord) : infWordShuffleList u 1 = [u] := by
  simp [infWordShuffleList]

theorem infWordShuffleList_of_mul (a b : ℕ) (u v : InfWord) :
    infWordShuffleList (FreeMonoid.of a * u) (FreeMonoid.of b * v) =
      (infWordShuffleList u (FreeMonoid.of b * v)).map (FreeMonoid.of a * ·) ++
        (infWordShuffleList (FreeMonoid.of a * u) v).map (FreeMonoid.of b * ·) := by
  simp [infWordShuffleList, List.map_map, Function.comp_def, FreeMonoid.ofList_cons]

private noncomputable def rawLinearLift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : InfWord → V) : MonoidAlgebra ℚ InfWord →ₗ[ℚ] V :=
  (Finsupp.linearCombination ℚ f).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private lemma rawLinearLift_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : InfWord → V) (w : InfWord) (c : ℚ) :
    rawLinearLift f (MonoidAlgebra.single w c) = c • f w := by
  change Finsupp.linearCombination ℚ f (MonoidAlgebra.single w c).coeff = c • f w
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

private lemma rawLinear_eq_of_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : MonoidAlgebra ℚ InfWord →ₗ[ℚ] V}
    (h : ∀ w, L₁ (MonoidAlgebra.single w 1) = L₂ (MonoidAlgebra.single w 1)) : L₁ = L₂ := by
  ext w
  exact h w

private lemma rawBilinear_eq_of_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B₁ B₂ : MonoidAlgebra ℚ InfWord →ₗ[ℚ] MonoidAlgebra ℚ InfWord →ₗ[ℚ] V}
    (h : ∀ u v, B₁ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      B₂ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) : B₁ = B₂ :=
  rawLinear_eq_of_single fun u ↦ rawLinear_eq_of_single fun v ↦ h u v

private lemma submodule_list_sum_mem {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (S : Submodule ℚ M) {l : List M} (hl : ∀ z ∈ l, z ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons z zs ih =>
    exact S.add_mem (hl z List.mem_cons_self) (ih fun w hw ↦ hl w (List.mem_cons_of_mem z hw))

private lemma list_mul_sum {R : Type*} [Semiring R] (r : R) (L : List R) :
    r * L.sum = (L.map (r * ·)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

/-- Underlying $\mathbb{Q}$-bilinear shuffle product on `MonoidAlgebra ℚ InfWord`. -/
noncomputable def infWordShuffle :
    MonoidAlgebra ℚ InfWord →ₗ[ℚ] MonoidAlgebra ℚ InfWord →ₗ[ℚ] MonoidAlgebra ℚ InfWord :=
  rawLinearLift fun u ↦ rawLinearLift fun v ↦
    ((infWordShuffleList u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

private lemma infWordShuffle_single_raw (u v : InfWord) (c d : ℚ) :
    infWordShuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((infWordShuffleList u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
  rw [infWordShuffle, rawLinearLift_single, LinearMap.smul_apply, rawLinearLift_single, smul_smul]

private lemma infWordShuffle_one_left_raw (f : MonoidAlgebra ℚ InfWord) :
    infWordShuffle 1 f = f :=
  LinearMap.congr_fun (rawLinear_eq_of_single (L₁ := infWordShuffle 1) (L₂ := LinearMap.id)
    fun v ↦ by
      change infWordShuffle (MonoidAlgebra.single 1 1) _ = _
      simp [infWordShuffle_single_raw]) f

private lemma infWordShuffle_one_right_raw (f : MonoidAlgebra ℚ InfWord) :
    infWordShuffle f 1 = f :=
  LinearMap.congr_fun (rawLinear_eq_of_single (L₁ := infWordShuffle.flip 1) (L₂ := LinearMap.id)
    fun u ↦ by
      change infWordShuffle _ (MonoidAlgebra.single 1 1) = _
      simp [infWordShuffle_single_raw]) f

private noncomputable def rawPrepend (a : ℕ) :
    MonoidAlgebra ℚ InfWord →ₗ[ℚ] MonoidAlgebra ℚ InfWord :=
  rawLinearLift fun w ↦ MonoidAlgebra.single (FreeMonoid.of a * w) 1

private lemma rawPrepend_single (a : ℕ) (w : InfWord) (c : ℚ) :
    rawPrepend a (MonoidAlgebra.single w c) = MonoidAlgebra.single (FreeMonoid.of a * w) c := by
  rw [rawPrepend, rawLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma rawPrepend_list_sum (a : ℕ) (L : List InfWord) :
    rawPrepend a (L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum =
      (L.map fun w ↦ MonoidAlgebra.single (FreeMonoid.of a * w) (1 : ℚ)).sum := by
  induction L with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, map_add, rawPrepend_single, ih]

private lemma rawShuffle_of_mul_single (a b : ℕ) (u v : InfWord) :
    infWordShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
        (MonoidAlgebra.single (FreeMonoid.of b * v) 1) =
      rawPrepend a (infWordShuffle (MonoidAlgebra.single u 1)
          (MonoidAlgebra.single (FreeMonoid.of b * v) 1)) +
        rawPrepend b (infWordShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
          (MonoidAlgebra.single v 1)) := by
  simp only [infWordShuffle_single_raw, mul_one, one_smul, infWordShuffleList_of_mul,
    List.map_append, List.sum_append]
  congr 1 <;> (rw [rawPrepend_list_sum, List.map_map]; rfl)

private lemma rawShuffle_of_mul_left (a b : ℕ) (u : InfWord) (g : MonoidAlgebra ℚ InfWord) :
    infWordShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1) (rawPrepend b g) =
      rawPrepend a (infWordShuffle (MonoidAlgebra.single u 1) (rawPrepend b g)) +
        rawPrepend b (infWordShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1) g) := by
  refine LinearMap.congr_fun (rawLinear_eq_of_single
    (L₁ := (infWordShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)).comp (rawPrepend b))
    (L₂ := (rawPrepend a).comp ((infWordShuffle (MonoidAlgebra.single u 1)).comp (rawPrepend b)) +
      (rawPrepend b).comp (infWordShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)))
    fun v ↦ ?_) g
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [rawPrepend_single, rawShuffle_of_mul_single]

private lemma rawShuffle_of_mul_right (a b : ℕ) (f : MonoidAlgebra ℚ InfWord) (v : InfWord) :
    infWordShuffle (rawPrepend a f) (MonoidAlgebra.single (FreeMonoid.of b * v) 1) =
      rawPrepend a (infWordShuffle f (MonoidAlgebra.single (FreeMonoid.of b * v) 1)) +
        rawPrepend b (infWordShuffle (rawPrepend a f) (MonoidAlgebra.single v 1)) := by
  refine LinearMap.congr_fun (rawLinear_eq_of_single
    (L₁ := (infWordShuffle.flip (MonoidAlgebra.single (FreeMonoid.of b * v) 1)).comp
      (rawPrepend a))
    (L₂ := (rawPrepend a).comp (infWordShuffle.flip (MonoidAlgebra.single (FreeMonoid.of b * v) 1))
      + (rawPrepend b).comp
        ((infWordShuffle.flip (MonoidAlgebra.single v 1)).comp (rawPrepend a)))
    fun u ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply]
  rw [rawPrepend_single, rawShuffle_of_mul_single]

private lemma infWordShuffle_comm_raw (f g : MonoidAlgebra ℚ InfWord) :
    infWordShuffle f g = infWordShuffle g f :=
  LinearMap.congr_fun (LinearMap.congr_fun (rawBilinear_eq_of_single (B₂ := infWordShuffle.flip)
    fun u v ↦ by
      simp only [LinearMap.flip_apply, infWordShuffle_single_raw, mul_one, one_smul]
      exact (((infListShuffle_perm_comm u.toList v.toList).map FreeMonoid.ofList).map
        fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq) f) g

private lemma infWordShuffle_assoc_single (u v w : InfWord) :
    infWordShuffle (infWordShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))
        (MonoidAlgebra.single w 1) =
      infWordShuffle (MonoidAlgebra.single u 1)
        (infWordShuffle (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1)) := by
  induction u using FreeMonoid.inductionOn' generalizing v w with
  | one =>
    change infWordShuffle (infWordShuffle 1 _) _ = infWordShuffle 1 _
    rw [infWordShuffle_one_left_raw, infWordShuffle_one_left_raw]
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing w with
    | one =>
      change infWordShuffle (infWordShuffle _ 1) _ = infWordShuffle _ (infWordShuffle 1 _)
      rw [infWordShuffle_one_right_raw, infWordShuffle_one_left_raw]
    | of_mul b v ihv =>
      induction w using FreeMonoid.inductionOn' with
      | one =>
        change infWordShuffle _ 1 = infWordShuffle _ (infWordShuffle _ 1)
        rw [infWordShuffle_one_right_raw, infWordShuffle_one_right_raw]
      | of_mul c w ihw =>
        have hau := congrArg (rawPrepend a)
          (ihu (FreeMonoid.of b * v) (FreeMonoid.of c * w))
        conv_rhs at hau => rw [rawShuffle_of_mul_single b c v w, map_add, map_add]
        have hcw := congrArg (rawPrepend c) ihw
        conv_lhs at hcw => rw [rawShuffle_of_mul_single a b u v, LinearMap.map_add₂, map_add]
        conv_lhs =>
          rw [rawShuffle_of_mul_single a b u v, LinearMap.map_add₂,
            rawShuffle_of_mul_right a c _ w, rawShuffle_of_mul_right b c _ w, hau, ihv]
        conv_rhs =>
          rw [rawShuffle_of_mul_single b c v w, map_add,
            rawShuffle_of_mul_left a b u _, rawShuffle_of_mul_left a c u _, ← hcw]
        abel

private lemma infWordShuffle_assoc_raw (f g h : MonoidAlgebra ℚ InfWord) :
    infWordShuffle (infWordShuffle f g) h = infWordShuffle f (infWordShuffle g h) := by
  refine LinearMap.congr_fun (rawLinear_eq_of_single
    (L₁ := (infWordShuffle.flip h).comp (infWordShuffle f))
    (L₂ := (infWordShuffle f).comp (infWordShuffle.flip h)) fun v ↦ ?_) g
  refine LinearMap.congr_fun (rawLinear_eq_of_single
    (L₁ := (infWordShuffle.flip h).comp (infWordShuffle.flip (MonoidAlgebra.single v 1)))
    (L₂ := infWordShuffle.flip (infWordShuffle (MonoidAlgebra.single v 1) h)) fun u ↦ ?_) f
  refine LinearMap.congr_fun (rawLinear_eq_of_single
    (L₁ := infWordShuffle (infWordShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)))
    (L₂ := (infWordShuffle (MonoidAlgebra.single u 1)).comp
      (infWordShuffle (MonoidAlgebra.single v 1))) fun w ↦ ?_) h
  exact infWordShuffle_assoc_single u v w

/-- The infinite-alphabet word shuffle algebra $(\mathbb{Q} W, \sha)$ over $\mathbb{Q}$, whose
underlying $\mathbb{Q}$-vector space is `MonoidAlgebra ℚ InfWord` and whose multiplication is
the commutative shuffle product $\sha$. -/
@[ext]
structure InfWordShuffleAlgebra where
  /-- Underlying element of `MonoidAlgebra ℚ InfWord`. -/
  toMonoidAlg : MonoidAlgebra ℚ InfWord

namespace InfWordShuffleAlgebra

/-- Wrap an element of `MonoidAlgebra ℚ InfWord` as an element of `InfWordShuffleAlgebra`. -/
@[expose] def ofMonoidAlg (x : MonoidAlgebra ℚ InfWord) : InfWordShuffleAlgebra := ⟨x⟩

@[simp, grind =]
theorem toMonoidAlg_ofMonoidAlg (x : MonoidAlgebra ℚ InfWord) :
    (ofMonoidAlg x).toMonoidAlg = x := rfl

@[simp, grind =]
theorem ofMonoidAlg_toMonoidAlg (x : InfWordShuffleAlgebra) :
    ofMonoidAlg x.toMonoidAlg = x := rfl

/-- Basis element `c • w` in `InfWordShuffleAlgebra` corresponding to word `w : InfWord` with
coefficient `c : ℚ`. -/
noncomputable def singleWord (w : InfWord) (c : ℚ) : InfWordShuffleAlgebra :=
  ofMonoidAlg (MonoidAlgebra.single w c)

theorem singleWord_def (w : InfWord) (c : ℚ) :
    singleWord w c = ofMonoidAlg (MonoidAlgebra.single w c) := by rfl

@[simp, grind =]
theorem toMonoidAlg_singleWord (w : InfWord) (c : ℚ) :
    (singleWord w c).toMonoidAlg = MonoidAlgebra.single w c := by rfl

noncomputable instance instZero : Zero InfWordShuffleAlgebra := ⟨ofMonoidAlg 0⟩
noncomputable instance instAdd : Add InfWordShuffleAlgebra :=
  ⟨fun x y ↦ ofMonoidAlg (x.toMonoidAlg + y.toMonoidAlg)⟩
noncomputable instance instNeg : Neg InfWordShuffleAlgebra :=
  ⟨fun x ↦ ofMonoidAlg (-x.toMonoidAlg)⟩
noncomputable instance instSub : Sub InfWordShuffleAlgebra :=
  ⟨fun x y ↦ ofMonoidAlg (x.toMonoidAlg - y.toMonoidAlg)⟩
noncomputable instance instSMulNat : SMul ℕ InfWordShuffleAlgebra :=
  ⟨fun n x ↦ ofMonoidAlg (n • x.toMonoidAlg)⟩
noncomputable instance instSMulInt : SMul ℤ InfWordShuffleAlgebra :=
  ⟨fun n x ↦ ofMonoidAlg (n • x.toMonoidAlg)⟩
noncomputable instance instSMulRat : SMul ℚ InfWordShuffleAlgebra :=
  ⟨fun c x ↦ ofMonoidAlg (c • x.toMonoidAlg)⟩
noncomputable instance instOne : One InfWordShuffleAlgebra := ⟨ofMonoidAlg 1⟩
noncomputable instance instMul : Mul InfWordShuffleAlgebra :=
  ⟨fun x y ↦ ofMonoidAlg (infWordShuffle x.toMonoidAlg y.toMonoidAlg)⟩

@[simp] theorem toMonoidAlg_zero : (0 : InfWordShuffleAlgebra).toMonoidAlg = 0 := rfl
@[simp] theorem toMonoidAlg_add (x y : InfWordShuffleAlgebra) :
    (x + y).toMonoidAlg = x.toMonoidAlg + y.toMonoidAlg := rfl
@[simp] theorem toMonoidAlg_neg (x : InfWordShuffleAlgebra) :
    (-x).toMonoidAlg = -x.toMonoidAlg := rfl
@[simp] theorem toMonoidAlg_sub (x y : InfWordShuffleAlgebra) :
    (x - y).toMonoidAlg = x.toMonoidAlg - y.toMonoidAlg := rfl
@[simp] theorem toMonoidAlg_smul_nat (n : ℕ) (x : InfWordShuffleAlgebra) :
    (n • x).toMonoidAlg = n • x.toMonoidAlg := rfl
@[simp] theorem toMonoidAlg_smul_int (n : ℤ) (x : InfWordShuffleAlgebra) :
    (n • x).toMonoidAlg = n • x.toMonoidAlg := rfl
@[simp] theorem toMonoidAlg_smul (c : ℚ) (x : InfWordShuffleAlgebra) :
    (c • x).toMonoidAlg = c • x.toMonoidAlg := rfl
@[simp] theorem toMonoidAlg_one : (1 : InfWordShuffleAlgebra).toMonoidAlg = 1 := rfl
@[simp] theorem toMonoidAlg_mul (x y : InfWordShuffleAlgebra) :
    (x * y).toMonoidAlg = infWordShuffle x.toMonoidAlg y.toMonoidAlg := rfl

noncomputable instance instAddCommGroup : AddCommGroup InfWordShuffleAlgebra where
  add_assoc _ _ _ := InfWordShuffleAlgebra.ext (add_assoc _ _ _)
  zero_add _ := InfWordShuffleAlgebra.ext (zero_add _)
  add_zero _ := InfWordShuffleAlgebra.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := InfWordShuffleAlgebra.ext (zero_smul ℕ _)
  nsmul_succ _ _ := InfWordShuffleAlgebra.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := InfWordShuffleAlgebra.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := InfWordShuffleAlgebra.ext (succ_nsmul _ _)
  zsmul_neg' _ _ := InfWordShuffleAlgebra.ext (negSucc_zsmul _ _)
  neg_add_cancel _ := InfWordShuffleAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := InfWordShuffleAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := InfWordShuffleAlgebra.ext (sub_eq_add_neg _ _)

noncomputable instance instModule : Module ℚ InfWordShuffleAlgebra where
  one_smul _ := InfWordShuffleAlgebra.ext (one_smul ℚ _)
  mul_smul _ _ _ := InfWordShuffleAlgebra.ext (mul_smul _ _ _)
  smul_zero _ := InfWordShuffleAlgebra.ext (smul_zero _)
  smul_add _ _ _ := InfWordShuffleAlgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := InfWordShuffleAlgebra.ext (add_smul _ _ _)
  zero_smul _ := InfWordShuffleAlgebra.ext (zero_smul ℚ _)

noncomputable instance instCommRing : CommRing InfWordShuffleAlgebra :=
  { instAddCommGroup with
    mul := (· * ·)
    one := 1
    mul_assoc := fun _ _ _ ↦ by
      exact InfWordShuffleAlgebra.ext (infWordShuffle_assoc_raw _ _ _)
    one_mul := fun _ ↦ by
      exact InfWordShuffleAlgebra.ext (infWordShuffle_one_left_raw _)
    mul_one := fun _ ↦ by
      exact InfWordShuffleAlgebra.ext (infWordShuffle_one_right_raw _)
    left_distrib := fun x _ _ ↦
      InfWordShuffleAlgebra.ext (map_add (infWordShuffle x.toMonoidAlg) _ _)
    right_distrib := fun _ _ _ ↦
      InfWordShuffleAlgebra.ext (LinearMap.map_add₂ infWordShuffle _ _ _)
    zero_mul := fun _ ↦ InfWordShuffleAlgebra.ext (LinearMap.map_zero₂ infWordShuffle _)
    mul_zero := fun x ↦ InfWordShuffleAlgebra.ext (map_zero (infWordShuffle x.toMonoidAlg))
    mul_comm := fun _ _ ↦ by
      exact InfWordShuffleAlgebra.ext (infWordShuffle_comm_raw _ _) }

noncomputable instance instAlgebra : Algebra ℚ InfWordShuffleAlgebra :=
  Algebra.ofModule
    (fun c _ _ ↦ InfWordShuffleAlgebra.ext (LinearMap.map_smul₂ infWordShuffle c _ _))
    (fun c x _ ↦ InfWordShuffleAlgebra.ext (map_smul (infWordShuffle x.toMonoidAlg) c _))

/-- $\mathbb{Q}$-linear isomorphism between `InfWordShuffleAlgebra` and
`MonoidAlgebra ℚ InfWord`. -/
noncomputable def toMonoidAlgLinearEquiv :
    InfWordShuffleAlgebra ≃ₗ[ℚ] MonoidAlgebra ℚ InfWord where
  toFun := toMonoidAlg
  invFun := ofMonoidAlg
  left_inv := ofMonoidAlg_toMonoidAlg
  right_inv := toMonoidAlg_ofMonoidAlg
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toMonoidAlg_list_sum (L : List InfWordShuffleAlgebra) :
    L.sum.toMonoidAlg = (L.map toMonoidAlg).sum := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp]
theorem singleWord_one_one : singleWord 1 1 = 1 :=
  InfWordShuffleAlgebra.ext rfl

@[simp]
theorem singleWord_zero (w : InfWord) : singleWord w 0 = 0 :=
  InfWordShuffleAlgebra.ext (by simp)

@[simp]
theorem singleWord_add (w : InfWord) (c d : ℚ) :
    singleWord w (c + d) = singleWord w c + singleWord w d :=
  InfWordShuffleAlgebra.ext (by simp [MonoidAlgebra.single_add])

@[simp]
theorem smul_singleWord (c d : ℚ) (w : InfWord) :
    c • singleWord w d = singleWord w (c * d) :=
  InfWordShuffleAlgebra.ext (by simp [MonoidAlgebra.smul_single])

end InfWordShuffleAlgebra

/-- Shuffle product of two single-word basis elements in `InfWordShuffleAlgebra`. -/
@[simp, grind =]
theorem infWordShuffle_single (u v : InfWord) (c d : ℚ) :
    InfWordShuffleAlgebra.singleWord u c * InfWordShuffleAlgebra.singleWord v d =
      (c * d) •
        ((infWordShuffleList u v).map fun w ↦ InfWordShuffleAlgebra.singleWord w 1).sum := by
  apply InfWordShuffleAlgebra.ext
  simp [InfWordShuffleAlgebra.toMonoidAlg_mul, InfWordShuffleAlgebra.toMonoidAlg_singleWord,
    infWordShuffle_single_raw, List.map_map, Function.comp_def]

theorem infWordShuffle_one_left (f : InfWordShuffleAlgebra) : 1 * f = f := one_mul f
theorem infWordShuffle_one_right (f : InfWordShuffleAlgebra) : f * 1 = f := mul_one f
theorem infWordShuffle_comm (f g : InfWordShuffleAlgebra) : f * g = g * f := mul_comm f g
theorem infWordShuffle_assoc (f g h : InfWordShuffleAlgebra) :
    (f * g) * h = f * (g * h) := mul_assoc f g h

/-- Linear operator prepending letter `a` to every word in `InfWordShuffleAlgebra`. -/
noncomputable def prependLetter (a : ℕ) :
    InfWordShuffleAlgebra →ₗ[ℚ] InfWordShuffleAlgebra :=
  InfWordShuffleAlgebra.toMonoidAlgLinearEquiv.symm.toLinearMap.comp
    ((rawPrepend a).comp InfWordShuffleAlgebra.toMonoidAlgLinearEquiv.toLinearMap)

@[simp]
theorem prependLetter_singleWord (a : ℕ) (w : InfWord) (c : ℚ) :
    prependLetter a (InfWordShuffleAlgebra.singleWord w c) =
      InfWordShuffleAlgebra.singleWord (FreeMonoid.of a * w) c :=
  InfWordShuffleAlgebra.ext (rawPrepend_single a w c)

/-- Recursive shuffle product identity on words beginning with letters `a` and `b`. -/
theorem mul_singleWord_cons (a b : ℕ) (u v : InfWord) :
    InfWordShuffleAlgebra.singleWord (FreeMonoid.of a * u) 1 *
        InfWordShuffleAlgebra.singleWord (FreeMonoid.of b * v) 1 =
      prependLetter a (InfWordShuffleAlgebra.singleWord u 1 *
          InfWordShuffleAlgebra.singleWord (FreeMonoid.of b * v) 1) +
        prependLetter b (InfWordShuffleAlgebra.singleWord (FreeMonoid.of a * u) 1 *
          InfWordShuffleAlgebra.singleWord v 1) :=
  InfWordShuffleAlgebra.ext (rawShuffle_of_mul_single a b u v)

/-! ### Part 2: Distinct-Variable Words $\mathbb{Q} W_1$ and Bijection $\phi$ -/

private def wordOfEntries : List (ℕ+ × ℕ+) → InfWord
  | [] => 1
  | (s, i) :: rest => FreeMonoid.of 0 ^ (s.val - 1) * FreeMonoid.of i.val * wordOfEntries rest

private lemma wordOfEntries_cons (s i : ℕ+) (rest : List (ℕ+ × ℕ+)) :
    wordOfEntries ((s, i) :: rest) =
      FreeMonoid.of 0 ^ (s.val - 1) * FreeMonoid.of i.val * wordOfEntries rest :=
  rfl

/-- Canonical word $x_0^{s_1 - 1} x_{i_1} \cdots x_0^{s_k - 1} x_{i_k} \in W_1$ associated to a
Chen fraction index `idx`. -/
def wordOfChenIdx (idx : ChenIdx) : InfWord :=
  wordOfEntries idx.entries

@[simp]
theorem wordOfChenIdx_empty : wordOfChenIdx ChenIdx.empty = 1 := by
  rfl

theorem wordOfChenIdx_cons (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) :
    wordOfChenIdx (idx.cons a i hi) =
      FreeMonoid.of 0 ^ (a.val - 1) * FreeMonoid.of i.val * wordOfChenIdx idx := by
  rfl

private lemma toList_of_pow (a : ℕ) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
    rfl

private lemma toList_wordOfEntries :
    ∀ l : List (ℕ+ × ℕ+),
      (wordOfEntries l).toList =
        l.flatMap fun p ↦ List.replicate (p.1.val - 1) 0 ++ [p.2.val]
  | [] => rfl
  | (s, i) :: rest => by
    rw [wordOfEntries_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_of_pow,
      FreeMonoid.toList_of, toList_wordOfEntries rest]
    simp

/-- The word length of `wordOfChenIdx idx` equals `idx.weight`. -/
theorem wordOfChenIdx_length (idx : ChenIdx) :
    (wordOfChenIdx idx).toList.length = idx.weight := by
  rcases idx with ⟨l, hn⟩
  induction l with
  | nil => exact rfl
  | cons p rest ih =>
    rcases p with ⟨s, i⟩
    have hi : i ∉ rest.map Prod.snd := (List.nodup_cons.mp hn).1
    have hrest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hn).2
    let idx' : ChenIdx := ⟨rest, hrest⟩
    have hcons : (⟨(s, i) :: rest, hn⟩ : ChenIdx) = idx'.cons s i hi := rfl
    rw [hcons, wordOfChenIdx_cons, ChenIdx.weight_cons, FreeMonoid.toList_mul,
      FreeMonoid.toList_mul, toList_of_pow, FreeMonoid.toList_of, List.length_append,
      List.length_append, List.length_replicate, List.length_singleton, ih hrest]
    have hs := s.pos
    dsimp only [idx']
    omega

/-- Filtering the nonzero letters of `wordOfChenIdx idx` recovers the ordered list of variable
indices `idx.entries.map (fun p ↦ p.2.val)`. -/
theorem posLetters_wordOfChenIdx (idx : ChenIdx) :
    ((wordOfChenIdx idx).toList.filter (· ≠ 0)) = idx.entries.map fun p ↦ p.2.val := by
  rw [wordOfChenIdx, toList_wordOfEntries]
  induction idx.entries with
  | nil => rfl
  | cons p rest ih =>
    have hp2 : p.2.val ≠ 0 := p.2.ne_zero
    have hrep : ((List.replicate (p.1.val - 1) (0 : ℕ)).filter (· ≠ 0)) = [] := by
      induction (p.1.val - 1) with
      | zero => rfl
      | succ m _ => simp [List.replicate_succ]
    rw [List.flatMap_cons, List.filter_append, List.filter_append, hrep, List.nil_append,
      List.filter_cons, ih, List.map_cons]
    simp [hp2]

private def mkPNatW (n : ℕ) (hn : 0 < n) : ℕ+ := ⟨n, hn⟩

private def entriesOfListAux (zeros : ℕ) : List ℕ → List (ℕ+ × ℕ+)
  | [] => []
  | 0 :: rest => entriesOfListAux (zeros + 1) rest
  | (n + 1) :: rest =>
      (mkPNatW (zeros + 1) (Nat.succ_pos _), mkPNatW (n + 1) (Nat.succ_pos _)) ::
        entriesOfListAux 0 rest

private lemma entriesOfListAux_replicate_zero :
    ∀ (m zeros : ℕ) (xs : List ℕ),
      entriesOfListAux zeros (List.replicate m 0 ++ xs) = entriesOfListAux (zeros + m) xs
  | 0, zeros, xs => by simp
  | m + 1, zeros, xs => by
    rw [List.replicate_succ, List.cons_append, entriesOfListAux,
      entriesOfListAux_replicate_zero m (zeros + 1) xs]
    congr 1; omega

private lemma entriesOfListAux_toList_wordOfEntries :
    ∀ l : List (ℕ+ × ℕ+), entriesOfListAux 0 (wordOfEntries l).toList = l
  | [] => rfl
  | (s, i) :: rest => by
    rw [toList_wordOfEntries, List.flatMap_cons, List.append_assoc,
      entriesOfListAux_replicate_zero]
    have hi_pos : 0 < i.val := i.pos
    have hi_eq : i.val = (i.val - 1) + 1 := by omega
    rw [List.singleton_append, hi_eq, entriesOfListAux, ← toList_wordOfEntries rest,
      entriesOfListAux_toList_wordOfEntries rest]
    congr 1
    ext
    · apply PNat.eq; have := s.pos; dsimp [mkPNatW]; omega
    · apply PNat.eq; dsimp [mkPNatW]; omega

/-- The map `wordOfChenIdx : ChenIdx → InfWord` is injective. -/
theorem wordOfChenIdx_injective : Function.Injective wordOfChenIdx := by
  intro idx₁ idx₂ h
  apply ChenIdx.ext
  have h1 := entriesOfListAux_toList_wordOfEntries idx₁.entries
  have h2 := entriesOfListAux_toList_wordOfEntries idx₂.entries
  rw [← h1, ← h2]
  exact congrArg (fun w : InfWord ↦ entriesOfListAux 0 w.toList) h

private lemma entriesOfListAux_map_snd_val :
    ∀ (zeros : ℕ) (xs : List ℕ),
      (entriesOfListAux zeros xs).map (fun p ↦ p.2.val) = xs.filter (· ≠ 0)
  | _, [] => rfl
  | zeros, 0 :: rest => by simp [entriesOfListAux, entriesOfListAux_map_snd_val (zeros + 1) rest]
  | zeros, (n + 1) :: rest => by
    simp [entriesOfListAux, mkPNatW, entriesOfListAux_map_snd_val 0 rest]

private lemma toList_wordOfEntries_of_entriesOfListAux :
    ∀ (zeros : ℕ) (xs : List ℕ),
      (zeros = 0 ∨ xs ≠ []) →
      xs.getLast? ≠ some 0 →
      (wordOfEntries (entriesOfListAux zeros xs)).toList = List.replicate zeros 0 ++ xs
  | 0, [], _, _ => rfl
  | zeros + 1, [], hne, _ => by
    rcases hne with h0 | hnil
    · exact absurd h0 (Nat.succ_ne_zero _)
    · exact absurd rfl hnil
  | zeros, 0 :: rest, _, hlast => by
    have hrest_ne : rest ≠ [] := fun hnil ↦ by subst hnil; simp at hlast
    have hlast' : rest.getLast? ≠ some 0 := by rwa [List.getLast?_cons_of_ne_nil hrest_ne] at hlast
    rw [entriesOfListAux,
      toList_wordOfEntries_of_entriesOfListAux (zeros + 1) rest (Or.inr hrest_ne) hlast',
      List.replicate_succ', List.append_assoc]
    rfl
  | zeros, (n + 1) :: rest, _, hlast => by
    have hlast' : rest.getLast? ≠ some 0 := by
      rcases eq_or_ne rest [] with rfl | hne
      · simp
      · rwa [List.getLast?_cons_of_ne_nil hne] at hlast
    rw [entriesOfListAux, wordOfEntries_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      toList_of_pow, FreeMonoid.toList_of,
      toList_wordOfEntries_of_entriesOfListAux 0 rest (Or.inl rfl) hlast']
    simp [mkPNatW]

private lemma getLast?_wordOfEntries_ne_zero :
    ∀ l : List (ℕ+ × ℕ+), (wordOfEntries l).toList.getLast? ≠ some 0
  | [] => by change ([] : List ℕ).getLast? ≠ some 0; simp
  | [(s, i)] => by rw [toList_wordOfEntries]; simp [List.getLast?_append, i.ne_zero]
  | _ :: q :: rest => by
    have hne : (wordOfEntries (q :: rest)).toList ≠ [] := fun hnil ↦ by
      have hlen : (wordOfEntries (q :: rest)).toList.length = 0 := by simp [hnil]
      rw [toList_wordOfEntries] at hlen; simp at hlen
    rw [wordOfEntries_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      List.getLast?_append_of_ne_nil _ hne]
    exact getLast?_wordOfEntries_ne_zero (q :: rest)

private lemma infListShuffle_ne_nil_of_cons_left (a : ℕ) (u v : List ℕ)
    {z : List ℕ} (hz : z ∈ infListShuffle (a :: u) v) : z ≠ [] := by
  cases v with
  | nil => rw [infListShuffle_nil_right, List.mem_singleton] at hz; exact hz ▸ List.cons_ne_nil _ _
  | cons b v' =>
    simp only [infListShuffle_cons_cons, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _

private lemma mem_infListShuffle_getLast {u v w : List ℕ} (hw : w ∈ infListShuffle u v)
    {a : ℕ} (ha : w.getLast? = some a) :
    u.getLast? = some a ∨ v.getLast? = some a := by
  induction u generalizing v w with
  | nil => simp only [infListShuffle_nil_left, List.mem_singleton] at hw; exact Or.inr (hw ▸ ha)
  | cons c us ihu =>
    induction v generalizing w with
    | nil => simp only [infListShuffle_nil_right, List.mem_singleton] at hw; exact Or.inl (hw ▸ ha)
    | cons d vs ihv =>
      simp only [infListShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have hzne : z ≠ [] := infListShuffle_ne_nil_of_cons_left d vs us
          ((infListShuffle_perm_comm us (d :: vs)).subset hz)
        cases hz_eq : z with
        | nil => exact absurd hz_eq hzne
        | cons _ _ =>
          rcases ihu hz (by rw [hz_eq] at ha ⊢; simpa using ha) with hu_l | hv_l
          · refine Or.inl ?_; cases us with | nil => simp at hu_l | cons _ _ => simpa using hu_l
          · exact Or.inr hv_l
      · have hzne : z ≠ [] := infListShuffle_ne_nil_of_cons_left c us vs hz
        cases hz_eq : z with
        | nil => exact absurd hz_eq hzne
        | cons _ _ =>
          rcases ihv hz (by rw [hz_eq] at ha ⊢; simpa using ha) with hu_l | hv_l
          · exact Or.inl hu_l
          · refine Or.inr ?_; cases vs with | nil => simp at hv_l | cons _ _ => simpa using hv_l

/-- Predicate characterizing words in $W_1 \subseteq W$, i.e., words of the form
$x_0^{s_1 - 1} x_{i_1} \cdots x_0^{s_k - 1} x_{i_k}$ with pairwise distinct
$i_1, \dots, i_k \ge 1$. -/
def IsDistinctVarWord (w : InfWord) : Prop :=
  ∃ idx : ChenIdx, wordOfChenIdx idx = w

theorem isDistinctVarWord_iff (w : InfWord) :
    IsDistinctVarWord w ↔ ∃ idx : ChenIdx, wordOfChenIdx idx = w :=
  Iff.rfl

@[simp]
theorem isDistinctVarWord_wordOfChenIdx (idx : ChenIdx) :
    IsDistinctVarWord (wordOfChenIdx idx) :=
  ⟨idx, rfl⟩

/-- The $\mathbb{Q}$-vector subspace $\mathbb{Q} W_1 \subseteq \mathbb{Q} W$ spanned by
distinct-variable words $W_1$. -/
noncomputable def DistinctWordSpace : Submodule ℚ InfWordShuffleAlgebra :=
  Submodule.span ℚ (Set.range fun idx : ChenIdx ↦
    InfWordShuffleAlgebra.singleWord (wordOfChenIdx idx) 1)

private theorem linearIndependent_singleWord_wordOfChenIdx :
    LinearIndependent ℚ (fun idx : ChenIdx ↦
      InfWordShuffleAlgebra.singleWord (wordOfChenIdx idx) 1) := by
  rw [linearIndependent_iff']
  intro S c hsum idx hidx
  let evalCoeff : InfWordShuffleAlgebra →ₗ[ℚ] ℚ :=
    ((Finsupp.lapply (wordOfChenIdx idx)).comp
      (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap).comp
      InfWordShuffleAlgebra.toMonoidAlgLinearEquiv.toLinearMap
  have heval : ∀ (j : ChenIdx) (r : ℚ),
      evalCoeff (r • InfWordShuffleAlgebra.singleWord (wordOfChenIdx j) 1) =
        Finsupp.single (wordOfChenIdx j) r (wordOfChenIdx idx) := fun j r ↦ by
    rw [InfWordShuffleAlgebra.smul_singleWord, mul_one]
    change (MonoidAlgebra.single (wordOfChenIdx j) r).coeff (wordOfChenIdx idx) = _
    rw [MonoidAlgebra.coeff_single]
  have h0 := congrArg evalCoeff hsum
  rw [map_sum, map_zero, Finset.sum_eq_single idx] at h0
  · rw [heval, Finsupp.single_eq_same] at h0
    exact h0
  · intro j _ hne
    rw [heval, Finsupp.single_eq_of_ne (fun h ↦ hne (wordOfChenIdx_injective h.symm))]
  · intro hnot
    exact absurd hidx hnot

/-- Canonical $\mathbb{Q}$-linear basis of $\mathbb{Q} W_1$ indexed by `ChenIdx`. -/
noncomputable def distinctWordBasis : Module.Basis ChenIdx ℚ DistinctWordSpace :=
  Module.Basis.span linearIndependent_singleWord_wordOfChenIdx

@[simp, grind =]
theorem coe_distinctWordBasis (idx : ChenIdx) :
    (distinctWordBasis idx : InfWordShuffleAlgebra) =
      InfWordShuffleAlgebra.singleWord (wordOfChenIdx idx) 1 := by
  exact congrArg Subtype.val
    (Module.Basis.span_apply linearIndependent_singleWord_wordOfChenIdx idx)

/-- The canonical $\mathbb{Q}$-linear isomorphism $\phi : \mathbb{Q} F^{\mathrm{Ch}}
\xrightarrow{\sim} \mathbb{Q} W_1$ sending $\binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}}$ to
$x_0^{s_1 - 1} x_{i_1} \cdots x_0^{s_k - 1} x_{i_k}$. -/
noncomputable def phiLinearEquiv : ChenFractionSpace ≃ₗ[ℚ] DistinctWordSpace :=
  chenBasis.equiv distinctWordBasis (Equiv.refl ChenIdx)

@[simp, grind =]
theorem phiLinearEquiv_chenFrac (idx : ChenIdx) :
    phiLinearEquiv (chenFrac idx) = distinctWordBasis idx := by
  change (chenBasis.equiv distinctWordBasis (Equiv.refl ChenIdx)) (chenBasis idx) = _
  simp

@[simp, grind =]
theorem phiLinearEquiv_symm_distinctWordBasis (idx : ChenIdx) :
    phiLinearEquiv.symm (distinctWordBasis idx) = chenFrac idx := by
  change (distinctWordBasis.equiv chenBasis (Equiv.refl ChenIdx)) (distinctWordBasis idx) =
    chenBasis idx
  simp

private noncomputable def idxOfList (w : List ℕ) : ChenIdx :=
  if hn : ((entriesOfListAux 0 w).map Prod.snd).Nodup then
    ⟨entriesOfListAux 0 w, hn⟩
  else
    ChenIdx.empty

private lemma idxOfList_toList_wordOfChenIdx (idx : ChenIdx) :
    idxOfList (wordOfChenIdx idx).toList = idx := by
  have heq : entriesOfListAux 0 (wordOfChenIdx idx).toList = idx.entries :=
    entriesOfListAux_toList_wordOfEntries idx.entries
  have hn : ((entriesOfListAux 0 (wordOfChenIdx idx).toList).map Prod.snd).Nodup := by
    rw [heq]; exact idx.nodup_vars
  dsimp only [idxOfList]
  simp only [hn, ↓reduceDIte]
  exact ChenIdx.ext heq

/-- Every shuffle of two disjoint-variable words in $W_1$ belongs to $W_1$ and preserves the
union of variable indices and the total weight. -/
theorem isDistinctVarWord_of_mem_infWordShuffleList {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) {w : InfWord}
    (hw : w ∈ infWordShuffleList (wordOfChenIdx idx₁) (wordOfChenIdx idx₂)) :
    ∃ idx' : ChenIdx,
      wordOfChenIdx idx' = w ∧
      idx'.varFinset = idx₁.varFinset ∪ idx₂.varFinset ∧
      idx'.weight = idx₁.weight + idx₂.weight := by
  rcases List.mem_map.mp hw with ⟨wL, hwL, rfl⟩
  have hperm := perm_append_of_mem_infListShuffle hwL
  have hfilter_perm :
      List.Perm (wL.filter (· ≠ 0))
        ((wordOfChenIdx idx₁).toList.filter (· ≠ 0) ++
          (wordOfChenIdx idx₂).toList.filter (· ≠ 0)) := by
    simpa [List.filter_append] using hperm.filter (fun x : ℕ ↦ decide (x ≠ 0))
  rw [posLetters_wordOfChenIdx idx₁, posLetters_wordOfChenIdx idx₂] at hfilter_perm
  have hval_inj : Function.Injective PNat.val := fun _ _ h ↦ PNat.eq h
  have hnodup_cat :
      ((idx₁.entries.map fun p ↦ p.2.val) ++ (idx₂.entries.map fun p ↦ p.2.val)).Nodup := by
    have hmap1 : (idx₁.entries.map fun p ↦ p.2.val) = (idx₁.entries.map Prod.snd).map PNat.val := by
      rw [List.map_map]; rfl
    have hmap2 : (idx₂.entries.map fun p ↦ p.2.val) = (idx₂.entries.map Prod.snd).map PNat.val := by
      rw [List.map_map]; rfl
    rw [hmap1, hmap2, List.nodup_append]
    refine ⟨idx₁.nodup_vars.map hval_inj, idx₂.nodup_vars.map hval_inj, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, hyx⟩
    have hxy : x = y := hval_inj hyx.symm
    subst hxy
    exact Finset.disjoint_left.mp hdisj
      (ChenIdx.mem_varFinset_iff.mpr hx) (ChenIdx.mem_varFinset_iff.mpr hy)
  have hnodup_filter : (wL.filter (· ≠ 0)).Nodup := hfilter_perm.nodup_iff.mpr hnodup_cat
  have hnodup_aux : ((entriesOfListAux 0 wL).map Prod.snd).Nodup := by
    refine List.Nodup.of_map (f := PNat.val) ?_
    rw [List.map_map]
    exact (entriesOfListAux_map_snd_val 0 wL).symm ▸ hnodup_filter
  let idx' : ChenIdx := ⟨entriesOfListAux 0 wL, hnodup_aux⟩
  have hlast : wL.getLast? ≠ some 0 := by
    intro h0
    rcases mem_infListShuffle_getLast hwL h0 with h1 | h2
    · exact getLast?_wordOfEntries_ne_zero idx₁.entries h1
    · exact getLast?_wordOfEntries_ne_zero idx₂.entries h2
  have hword : wordOfChenIdx idx' = FreeMonoid.ofList wL := by
    apply FreeMonoid.toListEquiv.injective
    change (wordOfEntries (entriesOfListAux 0 wL)).toList = wL
    rw [toList_wordOfEntries_of_entriesOfListAux 0 wL (Or.inl rfl) hlast]
    rfl
  have hvars : idx'.varFinset = idx₁.varFinset ∪ idx₂.varFinset := by
    ext j
    simp only [ChenIdx.mem_varFinset_iff, Finset.mem_union]
    have hmem_iff : ∀ l : List (ℕ+ × ℕ+),
        j ∈ l.map Prod.snd ↔ j.val ∈ l.map (fun p ↦ p.2.val) := fun l ↦ by
      have hm : l.map (fun p ↦ p.2.val) = (l.map Prod.snd).map PNat.val := by
        rw [List.map_map]; rfl
      rw [hm, List.mem_map_of_injective hval_inj]
    rw [hmem_iff idx'.entries, hmem_iff idx₁.entries, hmem_iff idx₂.entries]
    change j.val ∈ (entriesOfListAux 0 wL).map (fun p ↦ p.2.val) ↔ _
    rw [entriesOfListAux_map_snd_val, hfilter_perm.mem_iff, List.mem_append]
  have hweight : idx'.weight = idx₁.weight + idx₂.weight := by
    rw [← wordOfChenIdx_length idx', ← wordOfChenIdx_length idx₁, ← wordOfChenIdx_length idx₂,
      hword]
    exact length_eq_of_mem_infListShuffle hwL
  exact ⟨idx', hword, hvars, hweight⟩

/-- Closure of $\mathbb{Q} W_1$ under the shuffle product of disjoint-variable basis words. -/
theorem distinctWord_mul_mem {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) :
    (distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
      (distinctWordBasis idx₂ : InfWordShuffleAlgebra) ∈ DistinctWordSpace := by
  rw [coe_distinctWordBasis, coe_distinctWordBasis, infWordShuffle_single, mul_one, one_smul]
  refine submodule_list_sum_mem _ fun z hz ↦ ?_
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  obtain ⟨idx', hword, _, _⟩ := isDistinctVarWord_of_mem_infWordShuffleList hdisj hw
  rw [← hword, ← coe_distinctWordBasis]
  exact (distinctWordBasis idx').2

/-! ### Part 3: Disjoint-Variable Shuffle Multiplication Law for Chen Fractions -/

/-- Inverse linear map $\phi^{-1} : \mathbb{Q} W_1 \to \mathbb{Q} F^{\mathrm{Ch}}$. -/
noncomputable def chenOfDistinctWord : DistinctWordSpace →ₗ[ℚ] ChenFractionSpace :=
  phiLinearEquiv.symm.toLinearMap

private noncomputable def varSumRat (V : Finset ℕ+) : ChenRatFunc :=
  algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (∑ r ∈ V, MvPolynomial.X r)

private lemma varSumRat_ne_zero {V : Finset ℕ+} (hV : V.Nonempty) : varSumRat V ≠ 0 := by
  rw [varSumRat]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr ?_
  intro h0
  have heval := congrArg (MvPolynomial.aeval (fun _ : ℕ+ ↦ (1 : ℚ))) h0
  rw [map_zero, map_sum] at heval
  simp only [MvPolynomial.aeval_X, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero]
    at heval
  exact hV.ne_empty (Finset.card_eq_zero.mp heval)

private lemma varSumRat_union_of_disjoint {V₁ V₂ : Finset ℕ+} (hdisj : Disjoint V₁ V₂) :
    varSumRat (V₁ ∪ V₂) = varSumRat V₁ + varSumRat V₂ := by
  rw [varSumRat, varSumRat, varSumRat, Finset.sum_union hdisj, map_add]

private lemma varFinset_eq_of_entries_eq {idx₁ idx₂ : ChenIdx} (h : idx₁.entries = idx₂.entries) :
    idx₁.varFinset = idx₂.varFinset :=
  congrArg ChenIdx.varFinset (ChenIdx.ext h)

private lemma chenIdx_step {idx : ChenIdx} (hne : idx.entries ≠ []) :
    ∃ (a : ℕ) (idx' : ChenIdx),
      (wordOfChenIdx idx).toList = a :: (wordOfChenIdx idx').toList ∧
      idx'.weight + 1 = idx.weight ∧
      idx'.varFinset ⊆ idx.varFinset ∧
      chenEval idx = (varSumRat idx.varFinset)⁻¹ * chenEval idx' ∧
      ∀ (wIdx : ChenIdx) (V₂ : Finset ℕ+),
        wIdx.varFinset = idx'.varFinset ∪ V₂ →
        Disjoint idx.varFinset V₂ →
        ∃ wIdx' : ChenIdx,
          (wordOfChenIdx wIdx').toList = a :: (wordOfChenIdx wIdx).toList ∧
          wIdx'.varFinset = idx.varFinset ∪ V₂ ∧
          chenEval wIdx' = (varSumRat (idx.varFinset ∪ V₂))⁻¹ * chenEval wIdx := by
  cases he : idx.entries with
  | nil => exact absurd he hne
  | cons p rest =>
    rcases p with ⟨s, i⟩
    have hnodup_all : (((s, i) :: rest).map Prod.snd).Nodup := he ▸ idx.nodup_vars
    have hi_not : i ∉ rest.map Prod.snd := (List.nodup_cons.mp hnodup_all).1
    let idxRest : ChenIdx := ⟨rest, (List.nodup_cons.mp hnodup_all).2⟩
    have hidx_cons : idx = idxRest.cons s i hi_not := ChenIdx.ext he
    have hvar_idx : idx.varFinset = insert i idxRest.varFinset := by
      rw [hidx_cons, ChenIdx.varFinset_cons]
    by_cases hs1 : s.val = 1
    · refine ⟨i.val, idxRest, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hidx_cons, wordOfChenIdx_cons, hs1, Nat.sub_self, pow_zero, one_mul,
          FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
      · rw [hidx_cons, ChenIdx.weight_cons, hs1, add_comm]
      · intro x hx; rw [hvar_idx]; exact Finset.mem_insert_of_mem hx
      · rw [hidx_cons, chenEval_cons, hs1, pow_one, ← ChenIdx.cons_entries s i idxRest hi_not,
          chenTailSumPoly_eq_sum_varFinset (idxRest.cons s i hi_not), ← hidx_cons]; rfl
      · intro wIdx V₂ hwVar hdisjV₂
        have hi_not_w : i ∉ wIdx.entries.map Prod.snd := by
          rw [← ChenIdx.mem_varFinset_iff, hwVar, Finset.mem_union, not_or]
          exact ⟨by rwa [ChenIdx.mem_varFinset_iff],
            fun hV₂ ↦ Finset.disjoint_left.mp hdisjV₂ (hvar_idx ▸ Finset.mem_insert_self i _) hV₂⟩
        let wIdx' := wIdx.cons 1 i hi_not_w
        refine ⟨wIdx', ?_, ?_, ?_⟩
        · rw [wordOfChenIdx_cons, PNat.val_ofNat, Nat.sub_self, pow_zero, one_mul,
            FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
        · rw [ChenIdx.varFinset_cons, hwVar, hvar_idx, Finset.insert_union]
        · rw [chenEval_cons, PNat.val_ofNat, pow_one, ← ChenIdx.cons_entries 1 i wIdx hi_not_w,
            chenTailSumPoly_eq_sum_varFinset wIdx', ChenIdx.varFinset_cons, hwVar, hvar_idx,
            Finset.insert_union]; rfl
    · have hs_ge : 2 ≤ s.val := by have := s.pos; omega
      let s' : ℕ+ := ⟨s.val - 1, by omega⟩
      let idx' : ChenIdx := idxRest.cons s' i hi_not
      have hvar_eq : idx'.varFinset = idx.varFinset := by
        rw [hidx_cons, ChenIdx.varFinset_cons, ChenIdx.varFinset_cons]
      refine ⟨0, idx', ?_, ?_, hvar_eq.subset, ?_, ?_⟩
      · rw [hidx_cons, wordOfChenIdx_cons, wordOfChenIdx_cons, FreeMonoid.toList_mul,
          FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          toList_of_pow, toList_of_pow]
        have hsub : s.val - 1 = (s'.val - 1) + 1 := by dsimp [s']; omega
        rw [hsub, List.replicate_succ, List.cons_append, List.cons_append]
      · rw [hidx_cons, ChenIdx.weight_cons, ChenIdx.weight_cons]; dsimp [s']; omega
      · have hdenom : chenDenomPoly idx.entries =
            chenTailSumPoly idx.entries * chenDenomPoly idx'.entries := by
          rw [hidx_cons, ChenIdx.cons_entries, ChenIdx.cons_entries, chenDenomPoly_cons,
            chenDenomPoly_cons]
          have htail : chenTailSumPoly ((s, i) :: idxRest.entries) =
              chenTailSumPoly ((s', i) :: idxRest.entries) := rfl
          have hpow : s.val = s'.val + 1 := by dsimp [s']; omega
          rw [htail, hpow, pow_succ']; ring
        rw [chenEval_def, hdenom, map_mul, mul_inv, chenTailSumPoly_eq_sum_varFinset idx,
          ← chenEval_def]; rfl
      · intro wIdx V₂ hwVar _
        cases hwe : wIdx.entries with
        | nil =>
          have hempty : wIdx.varFinset = ∅ := (ChenIdx.ext hwe : wIdx = ChenIdx.empty) ▸
            ChenIdx.varFinset_empty
          rw [hwVar, hvar_eq, hvar_idx, Finset.insert_union] at hempty
          exact absurd hempty (Finset.insert_ne_empty _ _)
        | cons wp wrest =>
          rcases wp with ⟨ws, wi⟩
          have hwnodup_all : (((ws, wi) :: wrest).map Prod.snd).Nodup := hwe ▸ wIdx.nodup_vars
          have hwi_not : wi ∉ wrest.map Prod.snd := (List.nodup_cons.mp hwnodup_all).1
          let wRest : ChenIdx := ⟨wrest, (List.nodup_cons.mp hwnodup_all).2⟩
          have hw_cons : wIdx = wRest.cons ws wi hwi_not := ChenIdx.ext hwe
          let ws' : ℕ+ := ⟨ws.val + 1, Nat.succ_pos _⟩
          let wIdx' : ChenIdx := wRest.cons ws' wi hwi_not
          refine ⟨wIdx', ?_, ?_, ?_⟩
          · rw [hw_cons, wordOfChenIdx_cons, wordOfChenIdx_cons, FreeMonoid.toList_mul,
              FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
              toList_of_pow, toList_of_pow]
            have hws : ws'.val - 1 = (ws.val - 1) + 1 := by have := ws.pos; dsimp [ws']; omega
            rw [hws, List.replicate_succ, List.cons_append, List.cons_append]
          · dsimp only [wIdx']
            rw [ChenIdx.varFinset_cons, ← ChenIdx.varFinset_cons ws wi wRest hwi_not, ← hw_cons,
              hwVar, hvar_eq]
          · have hwdenom : chenDenomPoly wIdx'.entries =
                chenTailSumPoly wIdx.entries * chenDenomPoly wIdx.entries := by
              rw [hw_cons, ChenIdx.cons_entries, ChenIdx.cons_entries, chenDenomPoly_cons,
                chenDenomPoly_cons]
              have htail : chenTailSumPoly ((ws', wi) :: wRest.entries) =
                  chenTailSumPoly ((ws, wi) :: wRest.entries) := rfl
              rw [htail, show ws'.val = ws.val + 1 from rfl, pow_succ']; ring
            rw [chenEval_def, hwdenom, map_mul, mul_inv, chenTailSumPoly_eq_sum_varFinset wIdx,
              hwVar, hvar_eq, ← chenEval_def]; rfl

private noncomputable def shuffleEvalSum (idx₁ idx₂ : ChenIdx) : ChenRatFunc :=
  ((infListShuffle (wordOfChenIdx idx₁).toList (wordOfChenIdx idx₂).toList).map
    fun w ↦ chenEval (idxOfList w)).sum

private lemma coe_list_sum_submodule {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (S : Submodule ℚ M) (L : List S) :
    ((L.sum : S) : M) = (L.map Subtype.val).sum := by
  induction L with | nil => rfl | cons x xs ih => simp [ih]

private lemma shuffleEvalSum_eq_phi_symm {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) :
    ((phiLinearEquiv.symm
        ⟨(distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
          (distinctWordBasis idx₂ : InfWordShuffleAlgebra),
          distinctWord_mul_mem hdisj⟩ : ChenFractionSpace) : ChenRatFunc) =
      shuffleEvalSum idx₁ idx₂ := by
  let L := infListShuffle (wordOfChenIdx idx₁).toList (wordOfChenIdx idx₂).toList
  have hspan :
      (⟨(distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
          (distinctWordBasis idx₂ : InfWordShuffleAlgebra),
          distinctWord_mul_mem hdisj⟩ : DistinctWordSpace) =
        (L.map fun w ↦ distinctWordBasis (idxOfList w)).sum := by
    apply Subtype.ext
    change (distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
        (distinctWordBasis idx₂ : InfWordShuffleAlgebra) =
      ((L.map fun w ↦ distinctWordBasis (idxOfList w)).sum : DistinctWordSpace)
    rw [coe_list_sum_submodule, List.map_map, coe_distinctWordBasis, coe_distinctWordBasis,
      infWordShuffle_single, mul_one, one_smul, infWordShuffleList_def, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
    obtain ⟨idx', hword, _, _⟩ := isDistinctVarWord_of_mem_infWordShuffleList hdisj
      (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have hlist : (wordOfChenIdx idx').toList = w := by rw [hword]
    dsimp [Function.comp_def]
    rw [← hlist, idxOfList_toList_wordOfChenIdx, coe_distinctWordBasis, hword]
  rw [hspan, map_list_sum, coe_list_sum_submodule, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun w _ ↦ ?_)
  dsimp [Function.comp_def]
  rw [phiLinearEquiv_symm_distinctWordBasis, coe_chenFrac]

private lemma shuffleEvalSum_cons_branch {a : ℕ} {idxA idxB : ChenIdx} {V : Finset ℕ+}
    (hdisj : Disjoint idxA.varFinset idxB.varFinset)
    (hstep : ∀ wIdx : ChenIdx, wIdx.varFinset = idxA.varFinset ∪ idxB.varFinset →
      ∃ wIdx' : ChenIdx, (wordOfChenIdx wIdx').toList = a :: (wordOfChenIdx wIdx).toList ∧
        chenEval wIdx' = (varSumRat V)⁻¹ * chenEval wIdx) :
    ((infListShuffle (wordOfChenIdx idxA).toList (wordOfChenIdx idxB).toList).map
        ((fun w ↦ chenEval (idxOfList w)) ∘ (a :: ·))).sum =
      (varSumRat V)⁻¹ * shuffleEvalSum idxA idxB := by
  dsimp only [shuffleEvalSum]
  rw [list_mul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
  obtain ⟨wIdx, hword, hwVar, _⟩ := isDistinctVarWord_of_mem_infWordShuffleList hdisj
    (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hlist : (wordOfChenIdx wIdx).toList = w := by rw [hword]
  obtain ⟨wIdx', hword', heval'⟩ := hstep wIdx hwVar
  dsimp [Function.comp_def]
  rw [← hlist, ← hword', idxOfList_toList_wordOfChenIdx, idxOfList_toList_wordOfChenIdx, heval']

private lemma chenEval_mul_eq_shuffleEvalSum :
    ∀ (W : ℕ) (idx₁ idx₂ : ChenIdx),
      idx₁.weight + idx₂.weight = W →
      Disjoint idx₁.varFinset idx₂.varFinset →
      chenEval idx₁ * chenEval idx₂ = shuffleEvalSum idx₁ idx₂ := by
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro idx₁ idx₂ hW hdisj
    by_cases h1 : idx₁.entries = []
    · have hemp : idx₁ = ChenIdx.empty := ChenIdx.ext h1
      subst hemp
      simp [shuffleEvalSum, idxOfList_toList_wordOfChenIdx]
    · by_cases h2 : idx₂.entries = []
      · have hemp : idx₂ = ChenIdx.empty := ChenIdx.ext h2
        subst hemp
        simp [shuffleEvalSum, idxOfList_toList_wordOfChenIdx]
      · obtain ⟨a, idx₁', hw₁, hwt₁, hsub₁, heval₁, hstep₁⟩ := chenIdx_step h1
        obtain ⟨b, idx₂', hw₂, hwt₂, hsub₂, heval₂, hstep₂⟩ := chenIdx_step h2
        have hdisj₁' : Disjoint idx₁'.varFinset idx₂.varFinset := Disjoint.mono_left hsub₁ hdisj
        have hdisj₂' : Disjoint idx₁.varFinset idx₂'.varFinset := Disjoint.mono_right hsub₂ hdisj
        have ih₁ := ih _ (by omega) idx₁' idx₂ rfl hdisj₁'
        have ih₂ := ih _ (by omega) idx₁ idx₂' rfl hdisj₂'
        have hV₁_ne : idx₁.varFinset.Nonempty := by
          cases he : idx₁.entries with
          | nil => exact absurd he h1
          | cons p _ => exact ⟨p.2, ChenIdx.mem_varFinset_iff.mpr (by simp [he])⟩
        have hV₂_ne : idx₂.varFinset.Nonempty := by
          cases he : idx₂.entries with
          | nil => exact absurd he h2
          | cons p _ => exact ⟨p.2, ChenIdx.mem_varFinset_iff.mpr (by simp [he])⟩
        let X := varSumRat idx₁.varFinset
        let Y := varSumRat idx₂.varFinset
        have hX : X ≠ 0 := varSumRat_ne_zero hV₁_ne
        have hY : Y ≠ 0 := varSumRat_ne_zero hV₂_ne
        have hXY_eq : varSumRat (idx₁.varFinset ∪ idx₂.varFinset) = X + Y :=
          varSumRat_union_of_disjoint hdisj
        have hXY : X + Y ≠ 0 := hXY_eq ▸ varSumRat_ne_zero (hV₁_ne.mono Finset.subset_union_left)
        have hleft := shuffleEvalSum_cons_branch (V := idx₁.varFinset ∪ idx₂.varFinset) hdisj₁'
          fun wIdx hwVar ↦ let ⟨wIdx', hw', _, he'⟩ := hstep₁ wIdx idx₂.varFinset hwVar hdisj
            ⟨wIdx', hw', he'⟩
        have hright := shuffleEvalSum_cons_branch (V := idx₁.varFinset ∪ idx₂.varFinset) hdisj₂'
          fun wIdx hwVar ↦
            let ⟨wIdx', hw', _, he'⟩ :=
              hstep₂ wIdx idx₁.varFinset (by rw [hwVar, Finset.union_comm]) hdisj.symm
            ⟨wIdx', hw', by rwa [Finset.union_comm] at he'⟩
        have hshuf_split :
            shuffleEvalSum idx₁ idx₂ =
              (X + Y)⁻¹ * (shuffleEvalSum idx₁' idx₂ + shuffleEvalSum idx₁ idx₂') := by
          conv_lhs => rw [shuffleEvalSum, hw₁, hw₂, infListShuffle_cons_cons, List.map_append,
            List.sum_append, List.map_map, List.map_map, ← hw₁, ← hw₂, hleft, hright, hXY_eq,
            ← mul_add]
        rw [hshuf_split, ← ih₁, ← ih₂, heval₁, heval₂]
        dsimp only [X, Y] at hX hY hXY ⊢
        field_simp

/-- **Disjoint-variable Chen fraction multiplication theorem**: whenever `idx₁` and `idx₂` have
disjoint variable sets, the product `chenEval idx₁ * chenEval idx₂` in `ChenRatFunc` equals the
image under $\phi^{-1}$ of the shuffle product of the corresponding distinct-variable words. -/
theorem chenEval_mul_eq_shuffle {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) :
    chenEval idx₁ * chenEval idx₂ =
      (phiLinearEquiv.symm
        ⟨(distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
          (distinctWordBasis idx₂ : InfWordShuffleAlgebra),
          distinctWord_mul_mem hdisj⟩ : ChenRatFunc) := by
  rw [shuffleEvalSum_eq_phi_symm hdisj]
  exact chenEval_mul_eq_shuffleEvalSum _ idx₁ idx₂ rfl hdisj

/-- The space $\mathbb{Q} F^{\mathrm{Ch}}$ is closed under products of Chen fractions with
disjoint variable sets. -/
theorem chenEval_mul_mem_chenFractionSpace {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) :
    chenEval idx₁ * chenEval idx₂ ∈ ChenFractionSpace := by
  rw [chenEval_mul_eq_shuffle hdisj]
  exact (phiLinearEquiv.symm _).2

/-- Compatibility of $\phi$ with disjoint-variable multiplication: $\phi$ maps the product of
two disjoint-variable basis Chen fractions to the shuffle product of their images in
$\mathbb{Q} W_1$. -/
theorem phiLinearEquiv_mul_of_disjoint {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) :
    (phiLinearEquiv
        ⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hdisj⟩ :
          InfWordShuffleAlgebra) =
      (phiLinearEquiv (chenFrac idx₁) : InfWordShuffleAlgebra) *
        (phiLinearEquiv (chenFrac idx₂) : InfWordShuffleAlgebra) := by
  have heq :
      (⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hdisj⟩ :
          ChenFractionSpace) =
        phiLinearEquiv.symm
          ⟨(distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
            (distinctWordBasis idx₂ : InfWordShuffleAlgebra),
            distinctWord_mul_mem hdisj⟩ :=
    Subtype.ext (chenEval_mul_eq_shuffle hdisj)
  rw [heq, LinearEquiv.apply_symm_apply, phiLinearEquiv_chenFrac, phiLinearEquiv_chenFrac]

/-- Support preservation for disjoint-variable products: every Chen index `idx'` appearing in the
canonical basis expansion of `chenEval idx₁ * chenEval idx₂` has `idx'.varFinset =
idx₁.varFinset ∪ idx₂.varFinset` and `idx'.weight = idx₁.weight + idx₂.weight`. -/
theorem chenEval_mul_support_varFinset_weight {idx₁ idx₂ : ChenIdx}
    (hdisj : Disjoint idx₁.varFinset idx₂.varFinset) {idx' : ChenIdx}
    (hsupp : chenBasis.repr
      ⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hdisj⟩ idx' ≠ 0) :
    idx'.varFinset = idx₁.varFinset ∪ idx₂.varFinset ∧
      idx'.weight = idx₁.weight + idx₂.weight := by
  let L := infListShuffle (wordOfChenIdx idx₁).toList (wordOfChenIdx idx₂).toList
  have helem :
      (⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hdisj⟩ :
        ChenFractionSpace) = (L.map fun w ↦ chenBasis (idxOfList w)).sum := by
    apply Subtype.ext
    change chenEval idx₁ * chenEval idx₂ =
      ((L.map fun w ↦ chenBasis (idxOfList w)).sum : ChenRatFunc)
    rw [chenEval_mul_eq_shuffle hdisj, shuffleEvalSum_eq_phi_symm hdisj,
      coe_list_sum_submodule, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w _ ↦ ?_)
    exact (coe_chenFrac (idxOfList w)).symm
  rw [helem, map_list_sum] at hsupp
  have hmem_idx : ∃ w ∈ L, idxOfList w = idx' := by
    by_contra hnot
    push Not at hnot
    have hlist_eval : ∀ M : List (ChenIdx →₀ ℚ), (∀ f ∈ M, f idx' = 0) → M.sum idx' = 0 := by
      intro M; induction M with
      | nil => intro _; simp
      | cons f fs ih =>
        intro hM
        simp [hM f List.mem_cons_self, ih fun g hg ↦ hM g (List.mem_cons_of_mem f hg)]
    refine hsupp (hlist_eval _ fun f hf ↦ ?_)
    rcases List.mem_map.mp hf with ⟨_, hwL, rfl⟩
    rcases List.mem_map.mp hwL with ⟨w, hw, rfl⟩
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (hnot w hw).symm]
  rcases hmem_idx with ⟨w, hw, hidx'⟩
  obtain ⟨k, hword, hvars, hwt⟩ := isDistinctVarWord_of_mem_infWordShuffleList hdisj
    (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hlist : (wordOfChenIdx k).toList = w := by rw [hword]
  have hk : idx' = k := by rw [← hidx', ← hlist, idxOfList_toList_wordOfChenIdx]
  exact hk ▸ ⟨hvars, hwt⟩

/-! ### Part 4: Non-Multiplicativity Counterexample for Overlapping Variables -/

/-- Counterexample showing that $\phi : \mathbb{Q} F^{\mathrm{Ch}} \to \mathbb{Q} W_1$ is not an
algebra homomorphism without the disjoint-variable locality condition:
$\binom{1}{x_1}^2 = \binom{2}{x_1}$ maps under $\phi$ to $x_0 x_1$, whereas
$\phi(\binom{1}{x_1}) \sha \phi(\binom{1}{x_1}) = x_1 \sha x_1 = 2 x_1 x_1$. -/
theorem phiLinearEquiv_mul_self_ne_shuffle :
    let f := chenFrac (ChenIdx.ofLists [1] [1] rfl (by decide))
    let f2 := chenFrac (ChenIdx.ofLists [2] [1] rfl (by decide))
    (f : ChenRatFunc) * (f : ChenRatFunc) = (f2 : ChenRatFunc) ∧
      (phiLinearEquiv f2 : InfWordShuffleAlgebra) ≠
        (phiLinearEquiv f : InfWordShuffleAlgebra) *
          (phiLinearEquiv f : InfWordShuffleAlgebra) := by
  intro f f2
  refine ⟨?_, ?_⟩
  · simp [f, f2, coe_chenFrac, chenEval_def, ChenIdx.ofLists_entries, chenDenomPoly_cons,
      chenDenomPoly_nil, chenTailSumPoly_cons, chenTailSumPoly_nil, sq]
  · intro heq
    rw [phiLinearEquiv_chenFrac, phiLinearEquiv_chenFrac, coe_distinctWordBasis,
      coe_distinctWordBasis, infWordShuffle_single, mul_one, one_smul] at heq
    have hcoeff := congrArg (fun x : InfWordShuffleAlgebra ↦
      x.toMonoidAlg.coeff (wordOfChenIdx (ChenIdx.ofLists [2] [1] rfl (by decide)))) heq
    simp only [InfWordShuffleAlgebra.toMonoidAlg_singleWord, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hcoeff
    have hw2 : (wordOfChenIdx (ChenIdx.ofLists [2] [1] rfl (by decide))).toList = [0, 1] := by
      simp [wordOfChenIdx, ChenIdx.ofLists_entries, toList_wordOfEntries]
    have hw1 : (wordOfChenIdx (ChenIdx.ofLists [1] [1] rfl (by decide))).toList = [1] := by
      simp [wordOfChenIdx, ChenIdx.ofLists_entries, toList_wordOfEntries]
    have hlist : infWordShuffleList
        (wordOfChenIdx (ChenIdx.ofLists [1] [1] rfl (by decide)))
        (wordOfChenIdx (ChenIdx.ofLists [1] [1] rfl (by decide))) =
        [FreeMonoid.ofList [1, 1], FreeMonoid.ofList [1, 1]] := by
      simp [infWordShuffleList, hw1]
    rw [hlist] at hcoeff
    have hne_word : wordOfChenIdx (ChenIdx.ofLists [2] [1] rfl (by decide)) ≠
        FreeMonoid.ofList [1, 1] := by
      intro h
      have hl := congrArg FreeMonoid.toList h
      rw [hw2] at hl
      simp at hl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      InfWordShuffleAlgebra.toMonoidAlg_add, InfWordShuffleAlgebra.toMonoidAlg_singleWord,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hne_word] at hcoeff
    exact one_ne_zero hcoeff

/-! ### Part 5: Word Deconcatenation Coproduct and Shuffle Compatibility -/

/-- List-level deconcatenation coproduct
$\Delta(w) = \sum_{j=0}^{|w|} w_{< j} \otimes w_{\ge j}$. -/
def infListDeconcat (w : List ℕ) : List (List ℕ × List ℕ) :=
  (List.range (w.length + 1)).map fun j ↦ (w.take j, w.drop j)

@[simp]
theorem infListDeconcat_nil : infListDeconcat [] = [([], [])] := by
  simp [infListDeconcat]

theorem infListDeconcat_cons (a : ℕ) (u : List ℕ) :
    infListDeconcat (a :: u) =
      ([], a :: u) :: (infListDeconcat u).map fun pq ↦ (a :: pq.1, pq.2) := by
  simp only [infListDeconcat, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.take_zero, List.drop_zero, List.map_map]
  rfl

/-- Word-level deconcatenation coproduct
$\Delta : \mathbb{Q} W \to \mathbb{Q} W \otimes_{\mathbb{Q}} \mathbb{Q} W$. -/
noncomputable def infWordDeconcat :
    InfWordShuffleAlgebra →ₗ[ℚ] InfWordShuffleAlgebra ⊗[ℚ] InfWordShuffleAlgebra :=
  (rawLinearLift fun w : InfWord ↦
    ((infListDeconcat w.toList).map fun pq ↦
      InfWordShuffleAlgebra.singleWord (FreeMonoid.ofList pq.1) 1 ⊗ₜ[ℚ]
        InfWordShuffleAlgebra.singleWord (FreeMonoid.ofList pq.2) 1).sum).comp
    InfWordShuffleAlgebra.toMonoidAlgLinearEquiv.toLinearMap

@[simp]
theorem infWordDeconcat_singleWord (w : InfWord) (c : ℚ) :
    infWordDeconcat (InfWordShuffleAlgebra.singleWord w c) =
      c • ((infListDeconcat w.toList).map fun pq ↦
        InfWordShuffleAlgebra.singleWord (FreeMonoid.ofList pq.1) 1 ⊗ₜ[ℚ]
          InfWordShuffleAlgebra.singleWord (FreeMonoid.ofList pq.2) 1).sum := by
  rw [infWordDeconcat, LinearMap.comp_apply]
  exact rawLinearLift_single _ w c

@[simp]
theorem infWordDeconcat_one : infWordDeconcat 1 = (1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] 1 := by
  rw [← InfWordShuffleAlgebra.singleWord_one_one, infWordDeconcat_singleWord]
  simp

private lemma linear_eq_of_singleWord {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : InfWordShuffleAlgebra →ₗ[ℚ] V}
    (h : ∀ w, L₁ (InfWordShuffleAlgebra.singleWord w 1) =
      L₂ (InfWordShuffleAlgebra.singleWord w 1)) : L₁ = L₂ := by
  have hcomp :
      L₁.comp InfWordShuffleAlgebra.toMonoidAlgLinearEquiv.symm.toLinearMap =
        L₂.comp InfWordShuffleAlgebra.toMonoidAlgLinearEquiv.symm.toLinearMap :=
    rawLinear_eq_of_single fun w ↦ by
      change L₁ (InfWordShuffleAlgebra.ofMonoidAlg (MonoidAlgebra.single w 1)) =
        L₂ (InfWordShuffleAlgebra.ofMonoidAlg (MonoidAlgebra.single w 1))
      rw [← InfWordShuffleAlgebra.singleWord_def]
      exact h w
  ext x
  exact LinearMap.congr_fun hcomp x.toMonoidAlg

private lemma infWordDeconcat_prependLetter (a : ℕ) (x : InfWordShuffleAlgebra) :
    infWordDeconcat (prependLetter a x) =
      (1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] prependLetter a x +
        (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a)) (infWordDeconcat x) := by
  refine LinearMap.congr_fun (linear_eq_of_singleWord
    (L₁ := infWordDeconcat.comp (prependLetter a))
    (L₂ := ((TensorProduct.mk ℚ InfWordShuffleAlgebra InfWordShuffleAlgebra 1).comp
        (prependLetter a)) +
      (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a)).comp infWordDeconcat)
    fun w ↦ ?_) x
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.mk_apply]
  rw [prependLetter_singleWord, infWordDeconcat_singleWord, infWordDeconcat_singleWord,
    one_smul, one_smul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    infListDeconcat_cons, List.map_cons, List.sum_cons, FreeMonoid.ofList_nil,
    InfWordShuffleAlgebra.singleWord_one_one, FreeMonoid.ofList_cons, List.map_map, map_list_sum,
    List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun pq _ ↦ ?_)
  dsimp [Function.comp_def]
  rw [prependLetter_singleWord]

private lemma rTensor_prepend_mul_one_tmul (a : ℕ)
    (U : InfWordShuffleAlgebra ⊗[ℚ] InfWordShuffleAlgebra) (y : InfWordShuffleAlgebra) :
    (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a)) U *
        ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] y) =
      (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a))
        (U * ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] y)) := by
  induction U using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add U₁ U₂ ih₁ ih₂ => rw [map_add, add_mul, ih₁, ih₂, ← map_add, ← add_mul]

private lemma prepend_mul_prepend (a b : ℕ) (x y : InfWordShuffleAlgebra) :
    prependLetter a x * prependLetter b y =
      prependLetter a (x * prependLetter b y) + prependLetter b (prependLetter a x * y) := by
  refine LinearMap.congr_fun (linear_eq_of_singleWord
    (L₁ := (LinearMap.mul ℚ InfWordShuffleAlgebra (prependLetter a x)).comp (prependLetter b))
    (L₂ := (prependLetter a).comp
        ((LinearMap.mul ℚ InfWordShuffleAlgebra x).comp (prependLetter b)) +
      (prependLetter b).comp (LinearMap.mul ℚ InfWordShuffleAlgebra (prependLetter a x)))
    fun v ↦ ?_) y
  refine LinearMap.congr_fun (linear_eq_of_singleWord
    (L₁ := ((LinearMap.mul ℚ InfWordShuffleAlgebra).flip
        (prependLetter b (InfWordShuffleAlgebra.singleWord v 1))).comp (prependLetter a))
    (L₂ := (prependLetter a).comp ((LinearMap.mul ℚ InfWordShuffleAlgebra).flip
        (prependLetter b (InfWordShuffleAlgebra.singleWord v 1))) +
      (prependLetter b).comp (((LinearMap.mul ℚ InfWordShuffleAlgebra).flip
        (InfWordShuffleAlgebra.singleWord v 1)).comp (prependLetter a)))
    fun u ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    prependLetter_singleWord, mul_singleWord_cons]

private lemma rTensor_prepend_mul_rTensor_prepend (a b : ℕ)
    (U V : InfWordShuffleAlgebra ⊗[ℚ] InfWordShuffleAlgebra) :
    (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a)) U *
        (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter b)) V =
      (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a))
          (U * (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter b)) V) +
        (LinearMap.rTensor InfWordShuffleAlgebra (prependLetter b))
          ((LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a)) U * V) := by
  induction U using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    induction V using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        prepend_mul_prepend a b u₁ v₁, TensorProduct.add_tmul]
    | add V₁ V₂ ih₁ ih₂ => simp only [map_add, mul_add, ih₁, ih₂]; abel
  | add U₁ U₂ ih₁ ih₂ => simp only [map_add, add_mul, ih₁, ih₂]; abel

private lemma infWordDeconcat_mul_singleWord (u v : InfWord) :
    infWordDeconcat (InfWordShuffleAlgebra.singleWord u 1 * InfWordShuffleAlgebra.singleWord v 1) =
      infWordDeconcat (InfWordShuffleAlgebra.singleWord u 1) *
        infWordDeconcat (InfWordShuffleAlgebra.singleWord v 1) := by
  induction u using FreeMonoid.inductionOn' generalizing v with
  | one =>
    rw [InfWordShuffleAlgebra.singleWord_one_one, one_mul, infWordDeconcat_one,
      ← Algebra.TensorProduct.one_def, one_mul]
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' with
    | one =>
      rw [InfWordShuffleAlgebra.singleWord_one_one, mul_one, infWordDeconcat_one,
        ← Algebra.TensorProduct.one_def, mul_one]
    | of_mul b v ihv =>
      have hA := prependLetter_singleWord a u 1
      have hB := prependLetter_singleWord b v 1
      rw [mul_singleWord_cons, map_add, infWordDeconcat_prependLetter,
        infWordDeconcat_prependLetter, ihu (FreeMonoid.of b * v), ihv, ← hA, ← hB,
        infWordDeconcat_prependLetter, infWordDeconcat_prependLetter]
      set xa := prependLetter a (InfWordShuffleAlgebra.singleWord u 1)
      set xb := prependLetter b (InfWordShuffleAlgebra.singleWord v 1)
      set U := infWordDeconcat (InfWordShuffleAlgebra.singleWord u 1)
      set V := infWordDeconcat (InfWordShuffleAlgebra.singleWord v 1)
      set La := LinearMap.rTensor InfWordShuffleAlgebra (prependLetter a)
      set Lb := LinearMap.rTensor InfWordShuffleAlgebra (prependLetter b)
      have h1 : ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] xa) * ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] xb) =
          (1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] (xa * xb) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have h2 : ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] xa) * (Lb V) =
          Lb (((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] xa) * V) := by
        rw [mul_comm, rTensor_prepend_mul_one_tmul, mul_comm]
      have h3 : (La U) * ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] xb) =
          La (U * ((1 : InfWordShuffleAlgebra) ⊗ₜ[ℚ] xb)) :=
        rTensor_prepend_mul_one_tmul a U xb
      have h4 : (La U) * (Lb V) = La (U * Lb V) + Lb (La U * V) :=
        rTensor_prepend_mul_rTensor_prepend a b U V
      have hmul_ab : xa * xb =
          prependLetter a (InfWordShuffleAlgebra.singleWord u 1 * xb) +
            prependLetter b (xa * InfWordShuffleAlgebra.singleWord v 1) := by
        rw [hA, hB, mul_singleWord_cons]
      simp only [add_mul, mul_add, h1, h2, h3, h4, hmul_ab, TensorProduct.tmul_add, map_add]
      abel

/-- **Compatibility of word deconcatenation with the shuffle product**: the deconcatenation
coproduct $\Delta : (\mathbb{Q} W, \sha) \to \mathbb{Q} W \otimes_{\mathbb{Q}} \mathbb{Q} W$ is
a $\mathbb{Q}$-algebra homomorphism. -/
theorem infWordDeconcat_mul (f g : InfWordShuffleAlgebra) :
    infWordDeconcat (f * g) = infWordDeconcat f * infWordDeconcat g := by
  refine LinearMap.congr_fun (linear_eq_of_singleWord
    (L₁ := infWordDeconcat.comp (LinearMap.mul ℚ InfWordShuffleAlgebra f))
    (L₂ := (LinearMap.mul ℚ (InfWordShuffleAlgebra ⊗[ℚ] InfWordShuffleAlgebra)
        (infWordDeconcat f)).comp infWordDeconcat)
    fun v ↦ ?_) g
  refine LinearMap.congr_fun (linear_eq_of_singleWord
    (L₁ := infWordDeconcat.comp ((LinearMap.mul ℚ InfWordShuffleAlgebra).flip
        (InfWordShuffleAlgebra.singleWord v 1)))
    (L₂ := ((LinearMap.mul ℚ (InfWordShuffleAlgebra ⊗[ℚ] InfWordShuffleAlgebra)).flip
        (infWordDeconcat (InfWordShuffleAlgebra.singleWord v 1))).comp infWordDeconcat)
    fun u ↦ ?_) f
  exact infWordDeconcat_mul_singleWord u v

private lemma wordOfEntries_replicate_one :
    ∀ xs : List ℕ+,
      wordOfEntries (List.zip (List.replicate xs.length (1 : ℕ+)) xs) =
        FreeMonoid.ofList (xs.map PNat.val)
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, wordOfEntries_cons,
      PNat.val_ofNat, Nat.sub_self, pow_zero, one_mul, wordOfEntries_replicate_one xs,
      List.map_cons, FreeMonoid.ofList_cons]

/-- On unit-exponent words $x_{i_1} \cdots x_{i_k}$ (containing no $x_0$), the deconcatenation
coproduct splits into prefix and suffix unit-exponent words:
$\Delta(x_{i_1} \cdots x_{i_k}) = \sum_{j=0}^{k} (x_{i_1} \cdots x_{i_j}) \otimes
(x_{i_{j+1}} \cdots x_{i_k})$. -/
theorem infWordDeconcat_unitExp (xs : List ℕ+) (hnodup : xs.Nodup) :
    infWordDeconcat (InfWordShuffleAlgebra.singleWord
        (wordOfChenIdx (ChenIdx.ofLists (List.replicate xs.length 1) xs
          List.length_replicate hnodup)) 1) =
      ((List.range (xs.length + 1)).map fun j ↦
        InfWordShuffleAlgebra.singleWord
            (wordOfChenIdx (ChenIdx.ofLists (List.replicate (xs.take j).length 1) (xs.take j)
              List.length_replicate (hnodup.sublist (List.take_sublist j xs)))) 1 ⊗ₜ[ℚ]
          InfWordShuffleAlgebra.singleWord
            (wordOfChenIdx (ChenIdx.ofLists (List.replicate (xs.drop j).length 1) (xs.drop j)
              List.length_replicate (hnodup.sublist (List.drop_sublist j xs)))) 1).sum := by
  rw [infWordDeconcat_singleWord, one_smul]
  have hw_eq :
      (wordOfChenIdx (ChenIdx.ofLists (List.replicate xs.length 1) xs
        List.length_replicate hnodup)).toList = xs.map PNat.val := by
    rw [wordOfChenIdx, ChenIdx.ofLists_entries, wordOfEntries_replicate_one]
  rw [hw_eq, infListDeconcat, List.length_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)
  dsimp [Function.comp_def]
  rw [wordOfChenIdx, ChenIdx.ofLists_entries, wordOfEntries_replicate_one,
    wordOfChenIdx, ChenIdx.ofLists_entries, wordOfEntries_replicate_one,
    List.map_take, List.map_drop]

end Papers.arxiv_2401_01372
