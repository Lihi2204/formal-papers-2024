module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Foundations for Multiple Complexes and Closed Multi-Products

This module establishes the core algebraic and combinatorial infrastructure for multiple horizontal
and vertical complexes endowed with an associative `l`-ary multilinear product (`\cdot_l`),
internal multi-gradings, noncommutative `R`-algebra derivations (`TauCeti.derivationLieAlgebra`),
commutation relations, distributed vanishing ideals `\mathcal{I}(q)`, closed completions, maximal
differential orders `p(\phi)`, and admissible iterated differential words `\mathcal{D}_{\bm{J}}`
from Levin and Zuevsky, *The hierarchies of identities and closed products for multiple complexes*
(`arXiv:2405.16271`, Section 2 and Section 6).

## Main declarations

* `Papers.arxiv_2405_16271.MultiIndex`, `Papers.arxiv_2405_16271.shiftIndex`:
  the `\Z_\Z \times \Z_\Z` multi-index group `(ℤ →₀ ℤ) × (ℤ →₀ ℤ)` and single-slot index shift
  `n_i ↦ n_i + 1, m_i ↦ m_i - 1`.
* `Papers.arxiv_2405_16271.multiProd` and its API (`multiProd_def`, `multiProd_apply`,
  `multiProd_zero`, `multiProd_one`, `multiProd_two`, `multiProd_eq_zero_of_exists_zero`,
  `multiProd_const`, `multiProd_append`, `multiProd_mem_grade`, `multiProd_update_add`,
  `multiProd_update_smul`, `multiProd_update_neg`, `multiProd_update_zero`):
  the associative `l`-ary multilinear product `(Fin l → A) →ₘₗ[R] A` via
  `MultilinearMap.mkPiAlgebraFin`.
* `Papers.arxiv_2405_16271.deriv_map_list_prod`, `Papers.arxiv_2405_16271.deriv_map_multiProd`,
  `Papers.arxiv_2405_16271.IsHomogeneousDiff`, `IsHomogeneousDiff.iterate_mem`:
  the `l`-ary Leibniz rule and grading homogeneity under iterates for derivations in
  `TauCeti.derivationLieAlgebra R A`.
* `Papers.arxiv_2405_16271.DiffDir`, `DiffDir.opp`,
  `Papers.arxiv_2405_16271.SatisfiesCommRel`, `Papers.arxiv_2405_16271.SatisfiesEndCommRel`,
  `Papers.arxiv_2405_16271.IsZeroProduct`:
  horizontal/vertical differential direction indices and commutation relations.
* `Papers.arxiv_2405_16271.IsDistributedIdeal`,
  `Papers.arxiv_2405_16271.VanishesWhenDistributed`, `Papers.arxiv_2405_16271.VanishesPair`,
  `Papers.arxiv_2405_16271.HasDistributedMaxPower`, and monotonicity / compatibility bridges:
  distributed vanishing ideals `\mathcal{I}(q)` and maximal powers `q(\phi)`.
* `Papers.arxiv_2405_16271.IsClosedCompletion`, `apply_multiProd_of_isClosedCompletion`,
  `isClosedCompletion_of_forall_compl_eq_zero`,
  `isClosedCompletion_update_of_forall_compl_eq_zero`,
  `isClosedCompletion_update_of_eq_on_compl`:
  closed completions with respect to a differential.
* `Papers.arxiv_2405_16271.HasMaxDiffOrder`, `hasMaxDiffOrder_iff`,
  `Papers.arxiv_2405_16271.DiffWord`, `Papers.arxiv_2405_16271.evalDiffWord`,
  `Papers.arxiv_2405_16271.IsAdmissibleWord`, `evalDiffWord_mem_grade`:
  maximal differential orders `p(\phi)`, iterated differential words `\mathcal{D}_{\bm{J}}`,
  recurrence admissibility, and multi-grading coherence.

## Source correspondence

* `identZ.tex` (Section 2, lines 886–1750;
  Section 6, lines 3497–3685):
  - Multi-index group `\Z_\Z \times \Z_\Z` and shifts (`n_i ↦ n_i + 1, m_i ↦ m_i - 1`,
    lines 896–967): `MultiIndex`, `shiftIndex`.
  - Associative `l`-ary product `\cdot_l` (`\eqref{tugo}`, lines 1126–1278, 1343–1388):
    `multiProd` and `multiProd_*`.
  - Leibniz rule (`\eqref{leibniz}`, lines 1396–1408) and homogeneous differentials:
    `TauCeti.derivationLieAlgebra`, `deriv_map_multiProd`, `IsHomogeneousDiff`.
  - Direction index and commutation relations (`\eqref{roda}`, lines 1107–1113, 1555–1578):
    `DiffDir`, `SatisfiesCommRel`, `SatisfiesEndCommRel`, `IsZeroProduct`.
  - Distributed ideals `\mathcal{I}(q)` and maximal powers `q(\phi)` (lines 1313–1364, 1520–1531):
    `IsDistributedIdeal`, `VanishesWhenDistributed`, `VanishesPair`, `HasDistributedMaxPower`.
  - Closed completions (`\eqref{mama}`, `\eqref{papa}`, lines 1429–1486): `IsClosedCompletion`.
  - Maximal differential orders `p(\phi)` and admissible differential words `\mathcal{D}_{\bm{J}}`
    (`\eqref{pirdos}`, `\eqref{pirdo}`, lines 1592–1712, 3501–3556): `HasMaxDiffOrder`,
    `DiffWord`, `evalDiffWord`, `IsAdmissibleWord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators

/-! ### Multi-index group and single-slot shifts -/

section MultiIndex

/-- The `ℤ`-indexed horizontal and vertical multi-index group `\Z_\Z \times \Z_\Z` of finitely
supported `ℤ`-valued sequences `(bm n, bm m)`. -/
abbrev MultiIndex : Type := (ℤ →₀ ℤ) × (ℤ →₀ ℤ)

/-- Single-slot index shift `n_i ↦ n_i + 1, m_i ↦ m_i - 1` corresponding to the action of the
`i`-th horizontal or vertical differential, leaving all other indices fixed. -/
noncomputable def shiftIndex (i : ℤ) : MultiIndex :=
  (Finsupp.single i 1, Finsupp.single i (-1))

/-- Defining equation of `shiftIndex`. -/
theorem shiftIndex_def (i : ℤ) :
    shiftIndex i = (Finsupp.single i 1, Finsupp.single i (-1)) :=
  (rfl)

@[simp]
theorem shiftIndex_fst (i : ℤ) : (shiftIndex i).1 = Finsupp.single i 1 :=
  (rfl)

@[simp]
theorem shiftIndex_snd (i : ℤ) : (shiftIndex i).2 = Finsupp.single i (-1) :=
  (rfl)

/-- Coordinate evaluation of the upper component of `shiftIndex i`. -/
theorem shiftIndex_fst_apply (i j : ℤ) : (shiftIndex i).1 j = if i = j then 1 else 0 := by
  simp [shiftIndex, Finsupp.single_apply]

/-- Coordinate evaluation of the lower component of `shiftIndex i`. -/
theorem shiftIndex_snd_apply (i j : ℤ) : (shiftIndex i).2 j = if i = j then -1 else 0 := by
  by_cases h : i = j <;> simp [shiftIndex, h]

/-- Adding the upper and lower components of `shiftIndex i` yields `0`. -/
theorem shiftIndex_fst_add_snd (i : ℤ) : (shiftIndex i).1 + (shiftIndex i).2 = 0 := by
  ext j
  by_cases h : i = j <;> simp [shiftIndex, h]

/-- Shifting by `shiftIndex i` increments the `i`-th upper coordinate by `1`. -/
theorem add_shiftIndex_fst_self (x : MultiIndex) (i : ℤ) :
    (x + shiftIndex i).1 i = x.1 i + 1 := by
  simp [shiftIndex]

/-- Shifting by `shiftIndex i` decrements the `i`-th lower coordinate by `1`. -/
theorem add_shiftIndex_snd_self (x : MultiIndex) (i : ℤ) :
    (x + shiftIndex i).2 i = x.2 i - 1 := by
  simp [shiftIndex, sub_eq_add_neg]

/-- Shifting by `shiftIndex i` leaves all coordinates `j ≠ i` unchanged. -/
theorem add_shiftIndex_of_ne (x : MultiIndex) {i j : ℤ} (hij : i ≠ j) :
    (x + shiftIndex i).1 j = x.1 j ∧ (x + shiftIndex i).2 j = x.2 j := by
  simp [shiftIndex, hij]

end MultiIndex

/-! ### Associative `l`-ary multilinear product -/

section MultiProd

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- The associative `l`-ary multilinear product `\cdot_l : A^l → A` over a commutative ring `R`
in an associative (not necessarily commutative) `R`-algebra `A`, realized via Mathlib's canonical
`MultilinearMap.mkPiAlgebraFin`. -/
noncomputable def multiProd (l : ℕ) : (Fin l → A) →ₘₗ[R] A :=
  MultilinearMap.mkPiAlgebraFin R l A

/-- Defining equation of `multiProd`. -/
theorem multiProd_def (l : ℕ) :
    multiProd R (A := A) l = MultilinearMap.mkPiAlgebraFin R l A :=
  (rfl)

@[simp]
theorem multiProd_apply {l : ℕ} (f : Fin l → A) :
    multiProd R l f = (List.ofFn f).prod :=
  (rfl)

/-- Nullary specialization of `multiProd`. -/
theorem multiProd_zero (f : Fin 0 → A) :
    multiProd R 0 f = 1 := by
  simp [multiProd_apply]

/-- Unary specialization of `multiProd`. -/
theorem multiProd_one (f : Fin 1 → A) :
    multiProd R 1 f = f 0 := by
  simp [multiProd_apply]

/-- Binary specialization of `multiProd`. -/
theorem multiProd_two (f : Fin 2 → A) :
    multiProd R 2 f = f 0 * f 1 := by
  simp [multiProd_apply, List.ofFn_succ]

/-- An `l`-ary product vanishes if any entry is zero. -/
theorem multiProd_eq_zero_of_exists_zero {l : ℕ} {f : Fin l → A} (h : ∃ i, f i = 0) :
    multiProd R l f = 0 := by
  obtain ⟨i, hi⟩ := h
  exact (multiProd R l).map_coord_zero i hi

/-- The `l`-ary product of a constant tuple equals the `l`-th power. -/
theorem multiProd_const (l : ℕ) (x : A) :
    multiProd R l (fun _ ↦ x) = x ^ l := by
  simp [multiProd_apply]

/-- Associativity of the `l`-ary product under concatenation of tuples. -/
theorem multiProd_append {l₁ l₂ : ℕ} (f : Fin l₁ → A) (g : Fin l₂ → A) :
    multiProd R (l₁ + l₂) (Fin.append f g) = multiProd R l₁ f * multiProd R l₂ g := by
  simp [multiProd_apply]

/-- Additivity of `multiProd` in a single slot `i`. -/
theorem multiProd_update_add {l : ℕ} (f : Fin l → A) (i : Fin l) (x y : A) :
    multiProd R l (Function.update f i (x + y)) =
      multiProd R l (Function.update f i x) + multiProd R l (Function.update f i y) :=
  (multiProd R l).map_update_add f i x y

/-- `R`-scalar homogeneity of `multiProd` in a single slot `i`. -/
theorem multiProd_update_smul {l : ℕ} (f : Fin l → A) (i : Fin l) (c : R) (x : A) :
    multiProd R l (Function.update f i (c • x)) =
      c • multiProd R l (Function.update f i x) :=
  (multiProd R l).map_update_smul f i c x

/-- Negation compatibility of `multiProd` in a single slot `i`. -/
theorem multiProd_update_neg {l : ℕ} (f : Fin l → A) (i : Fin l) (x : A) :
    multiProd R l (Function.update f i (-x)) = -multiProd R l (Function.update f i x) :=
  (multiProd R l).map_update_neg f i x

/-- Replacing any slot of `multiProd` with `0` yields `0`. -/
theorem multiProd_update_zero {l : ℕ} (f : Fin l → A) (i : Fin l) :
    multiProd R l (Function.update f i 0) = 0 :=
  (multiProd R l).map_update_zero f i

/-- Grading coherence (`\eqref{tugo}`): if every factor `f i` lies in `𝒜 (deg i)`, then
`multiProd R l f` lies in `𝒜 (∑ i, deg i)`. -/
theorem multiProd_mem_grade {ι : Type*} [AddCommGroup ι]
    (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜] {l : ℕ} {f : Fin l → A}
    {deg : Fin l → ι} (hf : ∀ i, f i ∈ 𝒜 (deg i)) :
    multiProd R l f ∈ 𝒜 (∑ i, deg i) := by
  rw [multiProd_apply]
  have hmem := SetLike.list_prod_ofFn_mem_graded (A := 𝒜) deg f hf
  simpa [Fin.sum_ofFn] using hmem

end MultiProd

/-! ### `l`-ary Leibniz formula and grading homogeneity for `TauCeti.derivationLieAlgebra` -/

section DerivationLeibniz

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Leibniz rule for a list product under a noncommutative `R`-algebra derivation
`D : TauCeti.derivationLieAlgebra R A`. -/
theorem deriv_map_list_prod (D : TauCeti.derivationLieAlgebra R A) (l : List A) :
    (D : Module.End R A) l.prod =
      ((List.finRange l.length).map
        (fun i : Fin l.length ↦ (l.set i ((D : Module.End R A) l[i])).prod)).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons, TauCeti.derivationLieAlgebra.leibniz, ih]
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons,
      List.set_cons_zero, List.prod_cons, Fin.val_zero]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    simp [List.set_cons_succ, List.prod_cons]

/-- The `l`-ary Leibniz formula (`\eqref{leibniz}`): applying a noncommutative derivation
`D : TauCeti.derivationLieAlgebra R A` to a multiple product distributes as the sum over all slots
of replacing that factor by `(D : Module.End R A) (f i)`. -/
theorem deriv_map_multiProd (D : TauCeti.derivationLieAlgebra R A) {l : ℕ} (f : Fin l → A) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ i : Fin l, multiProd R l (Function.update f i ((D : Module.End R A) (f i))) := by
  rw [multiProd_apply, deriv_map_list_prod D, ← List.sum_ofFn]
  have hlist :
      (List.finRange (List.ofFn f).length).map
          (fun i : Fin (List.ofFn f).length ↦
            ((List.ofFn f).set i ((D : Module.End R A) (List.ofFn f)[i])).prod) =
        List.ofFn
          (fun i : Fin l ↦ multiProd R l (Function.update f i ((D : Module.End R A) (f i)))) := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, multiProd_apply,
      List.ofFn_eq_map, (List.nodup_finRange l).map_update, List.mem_finRange, ↓reduceIte,
      List.idxOf_finRange]
    simp
  exact congrArg List.sum hlist

end DerivationLeibniz

section Homogeneous

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup ι]

/-- A derivation `D : TauCeti.derivationLieAlgebra R A` is homogeneous of degree `shift : ι` with
respect to a family of `R`-submodules `𝒜 : ι → Submodule R A` if `(D : Module.End R A)` maps
`𝒜 g` into `𝒜 (g + shift)` for every `g : ι`. -/
def IsHomogeneousDiff (𝒜 : ι → Submodule R A) (shift : ι)
    (D : TauCeti.derivationLieAlgebra R A) : Prop :=
  ∀ ⦃g : ι⦄ ⦃x : A⦄, x ∈ 𝒜 g → (D : Module.End R A) x ∈ 𝒜 (g + shift)

/-- Characterization of `IsHomogeneousDiff`. -/
theorem isHomogeneousDiff_iff {𝒜 : ι → Submodule R A} {shift : ι}
    {D : TauCeti.derivationLieAlgebra R A} :
    IsHomogeneousDiff 𝒜 shift D ↔
      ∀ ⦃g : ι⦄ ⦃x : A⦄, x ∈ 𝒜 g → (D : Module.End R A) x ∈ 𝒜 (g + shift) :=
  Iff.rfl

/-- Applying a homogeneous derivation maps `𝒜 g` into `𝒜 (g + shift)`. -/
theorem IsHomogeneousDiff.apply {𝒜 : ι → Submodule R A} {shift : ι}
    {D : TauCeti.derivationLieAlgebra R A} (hD : IsHomogeneousDiff 𝒜 shift D) {g : ι} {x : A}
    (hx : x ∈ 𝒜 g) : (D : Module.End R A) x ∈ 𝒜 (g + shift) :=
  hD hx

/-- Iterating a homogeneous derivation `r` times shifts grading by `r • shift`. -/
theorem IsHomogeneousDiff.iterate_mem {𝒜 : ι → Submodule R A} {shift : ι}
    {D : TauCeti.derivationLieAlgebra R A} (hD : IsHomogeneousDiff 𝒜 shift D) (r : ℕ) {g : ι}
    {x : A} (hx : x ∈ 𝒜 g) : ((D : Module.End R A) ^ r) x ∈ 𝒜 (g + r • shift) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, succ_nsmul, ← add_assoc]
    exact hD ih

end Homogeneous

/-! ### Differential direction indices and commutation relations -/

section DiffDir

/-- Direction index distinguishing horizontal (`horiz`) and vertical (`vert`) differentials. -/
inductive DiffDir : Type
  | horiz
  | vert
  deriving DecidableEq

/-- `Fintype` instance on `DiffDir`. -/
instance instFintypeDiffDir : Fintype DiffDir :=
  ⟨{.horiz, .vert}, fun a ↦ by cases a <;> simp⟩

namespace DiffDir

/-- The opposite differential direction (`\overline{a}`). -/
def opp : DiffDir → DiffDir
  | .horiz => .vert
  | .vert => .horiz

@[simp]
theorem opp_horiz : DiffDir.horiz.opp = .vert :=
  (rfl)

@[simp]
theorem opp_vert : DiffDir.vert.opp = .horiz :=
  (rfl)

@[simp]
theorem opp_opp (a : DiffDir) : a.opp.opp = a := by
  cases a <;> rfl

/-- The opposite direction of `a : DiffDir` is distinct from `a`. -/
theorem opp_ne (a : DiffDir) : a.opp ≠ a := by
  cases a <;> decide

/-- `a : DiffDir` is distinct from its opposite direction `a.opp`. -/
theorem ne_opp (a : DiffDir) : a ≠ a.opp :=
  (opp_ne a).symm

end DiffDir

section CommRel

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Scalar commutation relation `\eqref{roda}`: `d a (d b x) = coeff a b • d b (d a x)`. -/
def SatisfiesCommRel (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (coeff : DiffDir → DiffDir → R) : Prop :=
  ∀ (a b : DiffDir) (x : A),
    (d a : Module.End R A) ((d b : Module.End R A) x) =
      coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x)

/-- Characterization of `SatisfiesCommRel`. -/
theorem satisfiesCommRel_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} :
    SatisfiesCommRel d coeff ↔
      ∀ (a b : DiffDir) (x : A),
        (d a : Module.End R A) ((d b : Module.End R A) x) =
          coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x) :=
  Iff.rfl

/-- Applying a scalar commutation relation `SatisfiesCommRel`. -/
theorem SatisfiesCommRel.apply {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (h : SatisfiesCommRel d coeff) (a b : DiffDir) (x : A) :
    (d a : Module.End R A) ((d b : Module.End R A) x) =
      coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x) :=
  h a b x

/-- Endomorphism-valued commutation relation `\eqref{roda}`:
`d a (d b x) = op a b (d b (d a x))`. -/
def SatisfiesEndCommRel (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (op : DiffDir → DiffDir → Module.End R A) : Prop :=
  ∀ (a b : DiffDir) (x : A),
    (d a : Module.End R A) ((d b : Module.End R A) x) =
      op a b ((d b : Module.End R A) ((d a : Module.End R A) x))

/-- Characterization of `SatisfiesEndCommRel`. -/
theorem satisfiesEndCommRel_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {op : DiffDir → DiffDir → Module.End R A} :
    SatisfiesEndCommRel d op ↔
      ∀ (a b : DiffDir) (x : A),
        (d a : Module.End R A) ((d b : Module.End R A) x) =
          op a b ((d b : Module.End R A) ((d a : Module.End R A) x)) :=
  Iff.rfl

/-- Zero-product condition `d a ∘ d b = 0` for a pair of directions `a, b : DiffDir`. -/
def IsZeroProduct (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a b : DiffDir) : Prop :=
  ∀ x : A, (d a : Module.End R A) ((d b : Module.End R A) x) = 0

/-- Characterization of `IsZeroProduct`. -/
theorem isZeroProduct_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a b : DiffDir} :
    IsZeroProduct d a b ↔ ∀ x : A, (d a : Module.End R A) ((d b : Module.End R A) x) = 0 :=
  Iff.rfl

/-- Applying a zero-product condition `IsZeroProduct`. -/
theorem IsZeroProduct.apply {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a b : DiffDir}
    (h : IsZeroProduct d a b) (x : A) :
    (d a : Module.End R A) ((d b : Module.End R A) x) = 0 :=
  h x

/-- A scalar commutation relation induces the corresponding endomorphism commutation relation via
scalar multiplication. -/
theorem satisfiesCommRel_toEndCommRel {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} (h : SatisfiesCommRel d coeff) :
    SatisfiesEndCommRel d (fun a b ↦ coeff a b • 1) := by
  intro a b x
  simpa using h a b x

end CommRel

end DiffDir

/-! ### Distributed vanishing ideals and maximal powers -/

section DistributedIdeals

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- A subset `S : Set A` lies in the distributed ideal `\mathcal{I}(q)` if every `l`-ary product
containing at least `q` entries from `S` vanishes. -/
def IsDistributedIdeal (q : ℕ) (S : Set A) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
    s.card = q → (∀ i ∈ s, f i ∈ S) → multiProd R l f = 0

/-- A `q`-tuple `θ : Fin q → A` vanishes when distributed if every `l`-ary product containing the
entries `θ 0, …, θ (q - 1)` at distinct positions vanishes. -/
def VanishesWhenDistributed {q : ℕ} (θ : Fin q → A) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (emb : Fin q ↪ Fin l),
    (∀ j, f (emb j) = θ j) → multiProd R l f = 0

/-- A pair `(x, y)` vanishes when distributed at any two distinct slots of an `l`-ary product. -/
def VanishesPair (x y : A) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (i j : Fin l),
    i ≠ j → f i = x → f j = y → multiProd R l f = 0

/-- An element `x : A` has distributed maximal power at most `q` if every `l`-ary product
containing `q` copies of `x` at distinct positions vanishes. -/
def HasDistributedMaxPower (x : A) (q : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
    s.card = q → (∀ i ∈ s, f i = x) → multiProd R l f = 0

variable {R}

/-- Characterization of `IsDistributedIdeal`. -/
theorem isDistributedIdeal_iff {q : ℕ} {S : Set A} :
    IsDistributedIdeal R q S ↔
      ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
        s.card = q → (∀ i ∈ s, f i ∈ S) → multiProd R l f = 0 :=
  Iff.rfl

/-- Characterization of `VanishesWhenDistributed`. -/
theorem vanishesWhenDistributed_iff {q : ℕ} {θ : Fin q → A} :
    VanishesWhenDistributed R θ ↔
      ∀ (l : ℕ) (f : Fin l → A) (emb : Fin q ↪ Fin l),
        (∀ j, f (emb j) = θ j) → multiProd R l f = 0 :=
  Iff.rfl

/-- Characterization of `VanishesPair`. -/
theorem vanishesPair_iff {x y : A} :
    VanishesPair R x y ↔
      ∀ (l : ℕ) (f : Fin l → A) (i j : Fin l),
        i ≠ j → f i = x → f j = y → multiProd R l f = 0 :=
  Iff.rfl

/-- Characterization of `HasDistributedMaxPower`. -/
theorem hasDistributedMaxPower_iff {x : A} {q : ℕ} :
    HasDistributedMaxPower R x q ↔
      ∀ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
        s.card = q → (∀ i ∈ s, f i = x) → multiProd R l f = 0 :=
  Iff.rfl

/-- Applying `IsDistributedIdeal` to a product with `q` entries in `S`. -/
theorem IsDistributedIdeal.apply {q : ℕ} {S : Set A} (h : IsDistributedIdeal R q S)
    (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)) (hs : s.card = q) (hfs : ∀ i ∈ s, f i ∈ S) :
    multiProd R l f = 0 :=
  h l f s hs hfs

/-- Applying `VanishesWhenDistributed` along an embedding of `Fin q` into `Fin l`. -/
theorem VanishesWhenDistributed.apply {q : ℕ} {θ : Fin q → A}
    (h : VanishesWhenDistributed R θ) (l : ℕ) (f : Fin l → A) (emb : Fin q ↪ Fin l)
    (hfe : ∀ j, f (emb j) = θ j) :
    multiProd R l f = 0 :=
  h l f emb hfe

/-- Applying `VanishesPair` at two distinct slots. -/
theorem VanishesPair.apply {x y : A} (h : VanishesPair R x y) (l : ℕ) (f : Fin l → A)
    (i j : Fin l) (hij : i ≠ j) (hfi : f i = x) (hfj : f j = y) :
    multiProd R l f = 0 :=
  h l f i j hij hfi hfj

/-- Applying `HasDistributedMaxPower` to a product with `q` copies of `x`. -/
theorem HasDistributedMaxPower.apply {x : A} {q : ℕ} (h : HasDistributedMaxPower R x q)
    (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)) (hs : s.card = q)
    (hfs : ∀ i ∈ s, f i = x) :
    multiProd R l f = 0 :=
  h l f s hs hfs

/-- Distributed ideal membership is monotone in the threshold `q` and antitone in the subset `S`. -/
theorem IsDistributedIdeal.mono {q q' : ℕ} {S S' : Set A} (hq : q ≤ q') (hS : S' ⊆ S)
    (h : IsDistributedIdeal R q S) : IsDistributedIdeal R q' S' := by
  intro l f s hs hfs
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (hq.trans hs.symm.le)
  exact h l f t htc fun i hi ↦ hS (hfs i (hts hi))

/-- Any `q`-tuple of elements in a distributed ideal of order `q` vanishes when distributed. -/
theorem IsDistributedIdeal.vanishesWhenDistributed {q : ℕ} {S : Set A}
    (h : IsDistributedIdeal R q S) {θ : Fin q → A} (hθ : ∀ j, θ j ∈ S) :
    VanishesWhenDistributed R θ := by
  intro l f emb hfe
  refine h l f (Finset.univ.map emb) (by simp) fun i hi ↦ ?_
  rw [Finset.mem_map] at hi
  obtain ⟨j, -, rfl⟩ := hi
  simpa [hfe j] using hθ j

/-- Any two elements of a distributed ideal of order `2` form a vanishing pair. -/
theorem IsDistributedIdeal.vanishesPair {S : Set A} (h : IsDistributedIdeal R 2 S)
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : VanishesPair R x y := by
  intro l f i j hij hfi hfj
  have hcard : ({i, j} : Finset (Fin l)).card = 2 := Finset.card_pair hij
  refine h l f {i, j} hcard fun k hk ↦ ?_
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · simpa [hfi] using hx
  · rw [Finset.mem_singleton] at hk'
    subst hk'
    simpa [hfj] using hy

/-- Every member of a distributed ideal of order `q` has distributed maximal power at most `q`. -/
theorem IsDistributedIdeal.hasDistributedMaxPower {q : ℕ} {S : Set A}
    (h : IsDistributedIdeal R q S) {x : A} (hx : x ∈ S) : HasDistributedMaxPower R x q := by
  intro l f s hs hfs
  exact h l f s hs fun i hi ↦ (hfs i hi).symm ▸ hx

/-- Distributed maximal power `q` implies `x ^ q = 0`. -/
theorem HasDistributedMaxPower.pow_eq_zero {x : A} {q : ℕ}
    (h : HasDistributedMaxPower R x q) : x ^ q = 0 := by
  rw [← multiProd_const R q x]
  exact h q (fun _ ↦ x) Finset.univ (by simp) fun _ _ ↦ rfl

/-- Distributed maximal power is monotone in the exponent `q`. -/
theorem HasDistributedMaxPower.mono {x : A} {q q' : ℕ} (hq : q ≤ q')
    (h : HasDistributedMaxPower R x q) : HasDistributedMaxPower R x q' := by
  intro l f s hs hfs
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (hq.trans hs.symm.le)
  exact h l f t htc fun i hi ↦ hfs i (hts hi)

/-- An `l`-ary product containing at least `q` copies of an element of maximal power `q`
vanishes. -/
theorem HasDistributedMaxPower.of_ge_card {x : A} {q : ℕ}
    (h : HasDistributedMaxPower R x q) {l : ℕ} {f : Fin l → A} {s : Finset (Fin l)}
    (hq : q ≤ s.card) (hfs : ∀ i ∈ s, f i = x) : multiProd R l f = 0 :=
  h.mono hq l f s rfl hfs

/-- Symmetry of the distributed pair-vanishing relation `VanishesPair`. -/
theorem VanishesPair.symm {x y : A} (h : VanishesPair R x y) : VanishesPair R y x := by
  intro l f i j hij hfi hfj
  exact h l f j i hij.symm hfj hfi

/-- Equivalence between `VanishesPair R x y` and `VanishesWhenDistributed R ![x, y]`. -/
theorem VanishesPair.iff_vanishesWhenDistributed (x y : A) :
    VanishesPair R x y ↔ VanishesWhenDistributed R ![x, y] := by
  constructor
  · intro h l f emb hfe
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h l f (emb 0) (emb 1) (emb.injective.ne h01) (hfe 0) (hfe 1)
  · intro h l f i j hij hfi hfj
    let emb : Fin 2 ↪ Fin l :=
      ⟨![i, j], fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hij
        · exact absurd hab.symm hij
        · rfl⟩
    refine h l f emb fun k ↦ ?_
    fin_cases k
    · exact hfi
    · exact hfj

/-- In a commutative `R`-algebra `B`, `HasDistributedMaxPower R x q` is equivalent to
`x ^ q = 0`. -/
theorem hasDistributedMaxPower_iff_pow_eq_zero_comm {B : Type*} [CommRing B] [Algebra R B]
    (x : B) (q : ℕ) : HasDistributedMaxPower R x q ↔ x ^ q = 0 := by
  constructor
  · exact HasDistributedMaxPower.pow_eq_zero
  · intro hxq l f s hs hfs
    rw [multiProd_apply, Fin.prod_ofFn]
    rw [← Finset.prod_mul_prod_compl s f]
    have hprod_s : ∏ i ∈ s, f i = x ^ q := by
      calc
        ∏ i ∈ s, f i = ∏ _i ∈ s, x := Finset.prod_congr rfl hfs
        _ = x ^ s.card := Finset.prod_const x
        _ = x ^ q := by rw [hs]
    rw [hprod_s, hxq, zero_mul]

end DistributedIdeals

/-! ### Closed completions -/

section ClosedCompletion

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- A subset of slots `S : Finset (Fin l)` in a multiple product `multiProd R l f` has a closed
completion (`\eqref{mama}`, `\eqref{papa}`) with respect to `D : TauCeti.derivationLieAlgebra R A`
if the sum of the action of `D` over the complement `Sᶜ` vanishes. -/
def IsClosedCompletion (D : TauCeti.derivationLieAlgebra R A) {l : ℕ} (f : Fin l → A)
    (S : Finset (Fin l)) : Prop :=
  ∑ j ∈ Sᶜ, multiProd R l (Function.update f j ((D : Module.End R A) (f j))) = 0

variable {R}

/-- Characterization of `IsClosedCompletion`. -/
theorem isClosedCompletion_iff {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {S : Finset (Fin l)} :
    IsClosedCompletion R D f S ↔
      ∑ j ∈ Sᶜ, multiProd R l (Function.update f j ((D : Module.End R A) (f j))) = 0 :=
  Iff.rfl

/-- On a closed completion for `S`, applying `D` to `multiProd R l f` restricts the Leibniz sum to
slots in `S`. -/
theorem apply_multiProd_of_isClosedCompletion {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} (h : IsClosedCompletion R D f S) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ i ∈ S, multiProd R l (Function.update f i ((D : Module.End R A) (f i))) := by
  rw [deriv_map_multiProd D, ← Finset.sum_add_sum_compl S, isClosedCompletion_iff.mp h, add_zero]

/-- If `D` vanishes on every completion slot `j ∈ Sᶜ`, then `S` has a closed completion. -/
theorem isClosedCompletion_of_forall_compl_eq_zero {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} (h : ∀ j ∈ Sᶜ, (D : Module.End R A) (f j) = 0) :
    IsClosedCompletion R D f S := by
  rw [isClosedCompletion_iff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [h j hj, multiProd_update_zero]

/-- Updating a slot inside `S` preserves closedness when `D` vanishes on `Sᶜ`. -/
theorem isClosedCompletion_update_of_forall_compl_eq_zero {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    (h : ∀ j ∈ Sᶜ, (D : Module.End R A) (f j) = 0) {i : Fin l} (hi : i ∈ S) (x : A) :
    IsClosedCompletion R D (Function.update f i x) S := by
  refine isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦ ?_
  have hji : j ≠ i := fun hEq ↦ (Finset.mem_compl.mp hj) (hEq ▸ hi)
  rw [Function.update_of_ne hji]
  exact h j hj

/-- Any modification of `f` supported inside `S` preserves closedness when `D` vanishes on `Sᶜ`. -/
theorem isClosedCompletion_update_of_eq_on_compl {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f g : Fin l → A} {S : Finset (Fin l)}
    (hf : ∀ j ∈ Sᶜ, (D : Module.End R A) (f j) = 0) (hfg : ∀ j ∈ Sᶜ, g j = f j) :
    IsClosedCompletion R D g S := by
  refine isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦ ?_
  rw [hfg j hj]
  exact hf j hj

end ClosedCompletion

/-! ### Maximal differential orders and iterated differential words -/

section DiffWords

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Maximal differential order (`p(\phi)`): every iterate `D^s x` of order `s ≥ p` vanishes. -/
def HasMaxDiffOrder (D : TauCeti.derivationLieAlgebra R A) (x : A) (p : ℕ) : Prop :=
  ∀ s ≥ p, ((D : Module.End R A) ^ s) x = 0

@[simp]
theorem hasMaxDiffOrder_iff (D : TauCeti.derivationLieAlgebra R A) (x : A) (p : ℕ) :
    HasMaxDiffOrder D x p ↔ ((D : Module.End R A) ^ p) x = 0 := by
  constructor
  · intro h
    exact h p le_rfl
  · intro hp s hs
    exact Module.End.pow_map_zero_of_le hs hp

/-- A word of iterated directional differentials `[(a₁, r₁), …, (aₙ, rₙ)]` representing
`d_{a₁}^{r₁} ⋯ d_{aₙ}^{rₙ}` (`\eqref{pirdos}`). -/
abbrev DiffWord : Type := List (DiffDir × ℕ)

/-- Evaluation `\mathcal{D}_{\bm{J}}` of a differential word `J` as an `R`-linear endomorphism
of `A`, applying the rightmost pair first. -/
def evalDiffWord (d : DiffDir → TauCeti.derivationLieAlgebra R A) : DiffWord → A →ₗ[R] A
  | [] => LinearMap.id
  | (a, r) :: J' => ((d a : Module.End R A) ^ r).comp (evalDiffWord d J')

@[simp]
theorem evalDiffWord_nil (d : DiffDir → TauCeti.derivationLieAlgebra R A) :
    evalDiffWord d [] = LinearMap.id :=
  (rfl)

@[simp]
theorem evalDiffWord_cons (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a : DiffDir) (r : ℕ)
    (J : DiffWord) :
    evalDiffWord d ((a, r) :: J) = ((d a : Module.End R A) ^ r).comp (evalDiffWord d J) :=
  (rfl)

/-- Composition compatibility of `evalDiffWord` under list concatenation. -/
theorem evalDiffWord_append (d : DiffDir → TauCeti.derivationLieAlgebra R A) (J₁ J₂ : DiffWord) :
    evalDiffWord d (J₁ ++ J₂) = (evalDiffWord d J₁).comp (evalDiffWord d J₂) := by
  induction J₁ with
  | nil => simp
  | cons ar J ih =>
    simp [evalDiffWord, ih, LinearMap.comp_assoc]

/-- Evaluation of a singleton differential word `[(a, r)]`. -/
theorem evalDiffWord_singleton (d : DiffDir → TauCeti.derivationLieAlgebra R A) (a : DiffDir)
    (r : ℕ) :
    evalDiffWord d [(a, r)] = (d a : Module.End R A) ^ r := by
  simp [evalDiffWord]

/-- Admissibility of a differential word `J` on `x : A` with respect to an order bound function
`maxOrd : DiffDir → A → WithTop ℕ` (`\eqref{pirdo}`, where `⊤` denotes no finite maximal
differential order): every step `(a, r)` satisfies
`(r : WithTop ℕ) < maxOrd a (evalDiffWord d J' x)` where `J'` is the inner word applied to `x`. -/
def IsAdmissibleWord (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) : DiffWord → A → Prop
  | [], _ => True
  | (a, r) :: J', x =>
    IsAdmissibleWord d maxOrd J' x ∧ (r : WithTop ℕ) < maxOrd a (evalDiffWord d J' x)

@[simp]
theorem isAdmissibleWord_nil (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) (x : A) : IsAdmissibleWord d maxOrd [] x :=
  trivial

@[simp]
theorem isAdmissibleWord_cons (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) (a : DiffDir) (r : ℕ) (J' : DiffWord) (x : A) :
    IsAdmissibleWord d maxOrd ((a, r) :: J') x ↔
      IsAdmissibleWord d maxOrd J' x ∧ (r : WithTop ℕ) < maxOrd a (evalDiffWord d J' x) :=
  Iff.rfl

/-- Multi-grading coherence of `evalDiffWord` for homogeneous directional differentials. -/
theorem evalDiffWord_mem_grade {ι : Type*} [AddCommGroup ι] (𝒜 : ι → Submodule R A)
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) (J : DiffWord) {g : ι} {x : A}
    (hx : x ∈ 𝒜 g) :
    evalDiffWord d J x ∈ 𝒜 (g + (J.map fun ar ↦ ar.2 • shift ar.1).sum) := by
  induction J with
  | nil => simpa using hx
  | cons ar J' ih =>
    rcases ar with ⟨a, r⟩
    simp only [evalDiffWord_cons, LinearMap.comp_apply, List.map_cons, List.sum_cons]
    have hmem := (hd a).iterate_mem r ih
    rwa [add_comm (r • shift a), ← add_assoc]

end DiffWords

end Papers.arxiv_2405_16271
