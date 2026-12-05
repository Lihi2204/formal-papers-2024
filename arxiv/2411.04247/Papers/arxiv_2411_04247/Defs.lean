module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Indefinite Inner Product Spaces, Positive Vectors, and Fundamental Decompositions

Foundational definitions and pre-Hilbert geometry for Bagarello–Kużel, *"On Positive Vectors in
Indefinite Inner Product Spaces"* (`arXiv:2411.04247`, Sections 2.1 and 3.1).

## Main declarations

- `herm_self_im`, `ofReal_re_herm_self`, `re_herm_add_self`, `re_herm_smul_self`: basic
  reality, polarization, and quadratic-scaling identities for Hermitian sesquilinear forms.
- `IsIndefiniteForm`, `IsNondegenerateForm`: indefiniteness and non-degeneracy of a Hermitian
  sesquilinear form `B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ`.
- `posVecSet`, `negVecSet`, `neutralVecSet`: sets $\mathcal{F}_{++}$, $\mathcal{F}_{--}$, and
  neutral vectors of `B`.
- `IsLinearOnPos`, `IsFormUnitary`: linearity on $\mathcal{F}_{++}$ and `[·,·]`-unitarity.
- `IsPositiveSubspace`, `IsNegativeSubspace`, `IsNeutralSubspace`: definite and neutral
  subspaces.
- `FundamentalDecomp`, `DecompSpace`: fundamental decompositions
  $\mathcal{H} = \mathcal{L}_+ [\dot{+}] \mathcal{L}_-$, fundamental symmetry `toSymm`
  ($J_{\mathcal{L}}$), and the induced pre-Hilbert space
  $(\mathcal{H}, \langle\cdot,\cdot\rangle_{\mathcal{L}})$.
- `minkowskiForm`, `minkowskiForm_isIndefinite`, `minkowskiForm_isNondegenerate`,
  `mem_posVecSet_minkowskiForm_iff`: Minkowski space $\mathbb{R}^4$ indefinite inner product
  example.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`):
- Section 2.1 (`\label{s2.1}`, L264–308): indefinite inner product space, $\mathcal{F}_{++}$,
  $\mathcal{F}_{--}$, neutral vectors, Minkowski $\mathbb{R}^4$ Example 1 (`L296-301`), linearity
  on $\mathcal{F}_{++}$.
- Section 3.1 (`\label{s3.1}`, L560–617): positive/negative/neutral subspaces, fundamental
  decompositions, definite inner product, fundamental symmetry
  $J_{\mathcal{L}}$.

## Formalization Notes

In `main.tex:290` and `main.tex:308`, scalar multiplication on $\mathcal{F}_{++}$ writes `c ∈ ℂ`
where `c ≠ 0` is required since `[0, 0] = 0 ∉ F_{++}`; we include `c ≠ 0` explicitly in
`IsLinearOnPos`.
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2411_04247

section HermitianFormBasics

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- For a Hermitian sesquilinear form `B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ`, `[x, x]` is real, i.e., has zero
imaginary part. -/
@[simp]
theorem herm_self_im (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (x : H) :
    (B x x).im = 0 := by
  have h : starRingEnd ℂ (B x x) = B x x := hB.eq x x
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- For a Hermitian sesquilinear form `B`, `((B x x).re : ℂ) = B x x`. -/
theorem ofReal_re_herm_self (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (x : H) :
    ((B x x).re : ℂ) = B x x :=
  Complex.ext rfl (herm_self_im B hB x).symm

/-- Polarization identity `Re [x + y, x + y] = Re [x, x] + 2 Re [x, y] + Re [y, y]` for a
Hermitian sesquilinear form `B`. -/
theorem re_herm_add_self (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (x y : H) :
    (B (x + y) (x + y)).re = (B x x).re + 2 * (B x y).re + (B y y).re := by
  have hexp : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, LinearMap.add_apply]; ring
  have hyx : (B y x).re = (B x y).re := by
    simpa only [Complex.conj_re] using (congrArg Complex.re (hB.eq x y)).symm
  rw [hexp]
  simp only [Complex.add_re, hyx]
  ring

/-- Quadratic scaling `Re [c • x, c • x] = ‖c‖ ^ 2 * Re [x, x]` for a Hermitian sesquilinear
form `B`. -/
theorem re_herm_smul_self (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (c : ℂ) (x : H) :
    (B (c • x) (c • x)).re = ‖c‖ ^ 2 * (B x x).re := by
  have hmul : B (c • x) (c • x) = (c * starRingEnd ℂ c) * B x x := by
    rw [map_smul (B (c • x)), map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul']
    norm_cast
  rw [hmul, hcc, ← ofReal_re_herm_self B hB x]
  norm_cast

/-- The set $\mathcal{F}_{++} = \{f \in \mathcal{H} : [f, f] > 0\}$ of positive vectors. -/
def posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : Set H :=
  {f | 0 < (B f f).re}

theorem posVecSet_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    posVecSet B = {f | 0 < (B f f).re} := by rw [posVecSet]

@[simp]
theorem mem_posVecSet_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : H} :
    f ∈ posVecSet B ↔ 0 < (B f f).re := by
  rw [posVecSet_def, Set.mem_ofPred_eq]

/-- The set $\mathcal{F}_{--} = \{f \in \mathcal{H} : [f, f] < 0\}$ of negative vectors. -/
def negVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : Set H :=
  {f | (B f f).re < 0}

theorem negVecSet_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    negVecSet B = {f | (B f f).re < 0} := by rw [negVecSet]

@[simp]
theorem mem_negVecSet_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : H} :
    f ∈ negVecSet B ↔ (B f f).re < 0 := by
  rw [negVecSet_def, Set.mem_ofPred_eq]

/-- The set $\{f \in \mathcal{H} : [f, f] = 0\}$ of neutral vectors. -/
def neutralVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : Set H :=
  {f | B f f = 0}

theorem neutralVecSet_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    neutralVecSet B = {f | B f f = 0} := by rw [neutralVecSet]

@[simp]
theorem mem_neutralVecSet_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : H} :
    f ∈ neutralVecSet B ↔ B f f = 0 := by
  rw [neutralVecSet_def, Set.mem_ofPred_eq]

theorem mem_neutralVecSet_iff_re {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (hB : B.IsSymm) {f : H} :
    f ∈ neutralVecSet B ↔ (B f f).re = 0 := by
  rw [mem_neutralVecSet_iff]
  constructor
  · intro h; simp [h]
  · intro h; rw [← ofReal_re_herm_self B hB f, h, Complex.ofReal_zero]

theorem posVecSet.smul {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    {c : ℂ} (hc : c ≠ 0) {f : H} (hf : f ∈ posVecSet B) :
    c • f ∈ posVecSet B := by
  rw [mem_posVecSet_iff] at hf ⊢
  rw [re_herm_smul_self B hB]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) hf

theorem negVecSet.smul {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    {c : ℂ} (hc : c ≠ 0) {f : H} (hf : f ∈ negVecSet B) :
    c • f ∈ negVecSet B := by
  rw [mem_negVecSet_iff] at hf ⊢
  rw [re_herm_smul_self B hB]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hc)) hf

theorem zero_notMem_posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : (0 : H) ∉ posVecSet B := by
  simp

theorem zero_notMem_negVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : (0 : H) ∉ negVecSet B := by
  simp

/-- A Hermitian sesquilinear form `B` is *indefinite* when both positive and negative vectors
exist. -/
def IsIndefiniteForm (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : Prop :=
  (posVecSet B).Nonempty ∧ (negVecSet B).Nonempty

theorem isIndefiniteForm_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    IsIndefiniteForm B = ((posVecSet B).Nonempty ∧ (negVecSet B).Nonempty) := by
  rw [IsIndefiniteForm]

theorem isIndefiniteForm_iff {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} :
    IsIndefiniteForm B ↔ (posVecSet B).Nonempty ∧ (negVecSet B).Nonempty := by
  rw [isIndefiniteForm_def]

/-- A sesquilinear form `B` is *non-degenerate* when `[f, g] = 0` for all `g` implies `f = 0`. -/
def IsNondegenerateForm (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : H, (∀ g : H, B f g = 0) → f = 0

theorem isNondegenerateForm_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    IsNondegenerateForm B = (∀ f : H, (∀ g : H, B f g = 0) → f = 0) := by
  rw [IsNondegenerateForm]

theorem isNondegenerateForm_iff_ker_eq_bot (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    IsNondegenerateForm B ↔ LinearMap.ker B = ⊥ := by
  rw [isNondegenerateForm_def]
  simp [Submodule.eq_bot_iff, LinearMap.ext_iff]

/-- A map `W : H → H` is *linear on `posVecSet B`* if it commutes with nonzero scalar multiples
(`c ≠ 0`, `f ∈ F_{++}`) and with sums staying in `posVecSet B`. -/
def IsLinearOnPos (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) : Prop :=
  (∀ c : ℂ, c ≠ 0 → ∀ f ∈ posVecSet B, W (c • f) = c • W f) ∧
    (∀ f ∈ posVecSet B, ∀ g ∈ posVecSet B, f + g ∈ posVecSet B → W (f + g) = W f + W g)

theorem isLinearOnPos_iff {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {W : H → H} :
    IsLinearOnPos B W ↔
      (∀ c : ℂ, c ≠ 0 → ∀ f ∈ posVecSet B, W (c • f) = c • W f) ∧
        (∀ f ∈ posVecSet B, ∀ g ∈ posVecSet B, f + g ∈ posVecSet B → W (f + g) = W f + W g) := by
  rw [IsLinearOnPos]

/-- A linear operator `U : H →ₗ[ℂ] H` is *unitary with respect to `B`* if it is bijective on `H`
and preserves `B` (`[U f, U g] = [f, g]`). -/
def IsFormUnitary (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (U : H →ₗ[ℂ] H) : Prop :=
  Function.Bijective U ∧ ∀ f g : H, B (U f) (U g) = B f g

theorem isFormUnitary_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (U : H →ₗ[ℂ] H) :
    IsFormUnitary B U = (Function.Bijective U ∧ ∀ f g : H, B (U f) (U g) = B f g) := by
  rw [IsFormUnitary]

theorem isFormUnitary_iff {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {U : H →ₗ[ℂ] H} :
    IsFormUnitary B U ↔ Function.Bijective U ∧ ∀ f g : H, B (U f) (U g) = B f g := by
  rw [isFormUnitary_def]

/-- A subspace `L ≤ H` is *positive* wrt `B` if every nonzero element lies in `F_{++}`. -/
def IsPositiveSubspace (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (L : Submodule ℂ H) : Prop :=
  ∀ f ∈ L, f ≠ 0 → 0 < (B f f).re

/-- A subspace `L ≤ H` is *negative* wrt `B` if every nonzero element lies in `F_{--}`. -/
def IsNegativeSubspace (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (L : Submodule ℂ H) : Prop :=
  ∀ f ∈ L, f ≠ 0 → (B f f).re < 0

/-- A subspace `L ≤ H` is *neutral* wrt `B` if every element satisfies `[f, f] = 0`. -/
def IsNeutralSubspace (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (L : Submodule ℂ H) : Prop :=
  ∀ f ∈ L, B f f = 0

@[simp]
theorem isPositiveSubspace_iff {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {L : Submodule ℂ H} :
    IsPositiveSubspace B L ↔ ∀ f ∈ L, f ≠ 0 → 0 < (B f f).re := by
  rw [IsPositiveSubspace]

@[simp]
theorem isNegativeSubspace_iff {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {L : Submodule ℂ H} :
    IsNegativeSubspace B L ↔ ∀ f ∈ L, f ≠ 0 → (B f f).re < 0 := by
  rw [IsNegativeSubspace]

@[simp]
theorem isNeutralSubspace_iff {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {L : Submodule ℂ H} :
    IsNeutralSubspace B L ↔ ∀ f ∈ L, B f f = 0 := by
  rw [IsNeutralSubspace]

end HermitianFormBasics

section FundamentalDecomposition

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- A *fundamental decomposition* `H = L_+ [⊕] L_-` of `(H, B)` consists of complementary
`B`-orthogonal subspaces `posSub` (positive) and `negSub` (negative). -/
@[ext]
structure FundamentalDecomp (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) where
  /-- The positive subspace $\mathcal{L}_+$. -/
  posSub : Submodule ℂ H
  /-- The negative subspace $\mathcal{L}_-$. -/
  negSub : Submodule ℂ H
  /-- Positivity of nonzero vectors in $\mathcal{L}_+$. -/
  pos_pos : IsPositiveSubspace B posSub
  /-- Negativity of nonzero vectors in $\mathcal{L}_-$. -/
  neg_neg : IsNegativeSubspace B negSub
  /-- Mutual `[·,·]`-orthogonality of $\mathcal{L}_+$ and $\mathcal{L}_-$. -/
  ortho : ∀ f ∈ posSub, ∀ g ∈ negSub, B f g = 0
  /-- Direct-sum decomposition $\mathcal{H} = \mathcal{L}_+ \dot{+} \mathcal{L}_-$. -/
  compl : IsCompl posSub negSub

namespace FundamentalDecomp

variable {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (L : FundamentalDecomp B)

/-- Positive projection `P_+ : H →ₗ[ℂ] H` onto `L.posSub` along `L.negSub`. -/
def posProj : H →ₗ[ℂ] H := L.posSub.projection L.negSub L.compl

/-- Negative projection `P_- : H →ₗ[ℂ] H` onto `L.negSub` along `L.posSub`. -/
def negProj : H →ₗ[ℂ] H := L.negSub.projection L.posSub L.compl.symm

theorem posProj_def : L.posProj = L.posSub.projection L.negSub L.compl := by rw [posProj]

theorem negProj_def : L.negProj = L.negSub.projection L.posSub L.compl.symm := by rw [negProj]

theorem posProj_mem (f : H) : L.posProj f ∈ L.posSub := by
  rw [posProj_def]
  exact Submodule.projection_apply_mem L.compl f

theorem negProj_mem (f : H) : L.negProj f ∈ L.negSub := by
  rw [negProj_def]
  exact Submodule.projection_apply_mem L.compl.symm f

@[simp]
theorem posProj_add_negProj (f : H) : L.posProj f + L.negProj f = f := by
  rw [posProj_def, negProj_def]
  exact Submodule.projection_add_projection_eq_self L.compl f

theorem posProj_eq_self_of_mem {f : H} (hf : f ∈ L.posSub) : L.posProj f = f := by
  rw [posProj_def]
  exact Submodule.projection_apply_of_mem_left L.compl hf

theorem posProj_eq_zero_of_mem_neg {f : H} (hf : f ∈ L.negSub) : L.posProj f = 0 := by
  rw [posProj_def]
  exact Submodule.projection_apply_of_mem_right L.compl hf

theorem negProj_eq_self_of_mem {f : H} (hf : f ∈ L.negSub) : L.negProj f = f := by
  rw [negProj_def]
  exact Submodule.projection_apply_of_mem_left L.compl.symm hf

theorem negProj_eq_zero_of_mem_pos {f : H} (hf : f ∈ L.posSub) : L.negProj f = 0 := by
  rw [negProj_def]
  exact Submodule.projection_apply_of_mem_right L.compl.symm hf

@[simp]
theorem posProj_idem (f : H) : L.posProj (L.posProj f) = L.posProj f :=
  L.posProj_eq_self_of_mem (L.posProj_mem f)

@[simp]
theorem negProj_idem (f : H) : L.negProj (L.negProj f) = L.negProj f :=
  L.negProj_eq_self_of_mem (L.negProj_mem f)

@[simp]
theorem posProj_negProj (f : H) : L.posProj (L.negProj f) = 0 :=
  L.posProj_eq_zero_of_mem_neg (L.negProj_mem f)

@[simp]
theorem negProj_posProj (f : H) : L.negProj (L.posProj f) = 0 :=
  L.negProj_eq_zero_of_mem_pos (L.posProj_mem f)

/-- Fundamental symmetry $J_{\mathcal{L}} = P_+ - P_-$ associated with `L`. -/
def toSymm : H →ₗ[ℂ] H := L.posProj - L.negProj

theorem toSymm_def : L.toSymm = L.posProj - L.negProj := by rw [toSymm]

theorem toSymm_apply (f : H) : L.toSymm f = L.posProj f - L.negProj f := by
  rw [toSymm_def, LinearMap.sub_apply]

@[simp]
theorem toSymm_involutive (f : H) : L.toSymm (L.toSymm f) = f := by
  simp only [toSymm_apply, map_sub, posProj_idem, negProj_posProj, posProj_negProj, negProj_idem]
  calc (L.posProj f - 0) - (0 - L.negProj f) = L.posProj f + L.negProj f := by abel
    _ = f := L.posProj_add_negProj f

theorem toSymm_comp_self : L.toSymm.comp L.toSymm = LinearMap.id := by
  ext f; exact L.toSymm_involutive f

theorem toSymm_bijective : Function.Bijective L.toSymm :=
  Function.Involutive.bijective L.toSymm_involutive

theorem toSymm_symm (hB : B.IsSymm) (f g : H) : B (L.toSymm f) g = B f (L.toSymm g) := by
  have h1 : B (L.posProj f) (L.negProj g) = 0 := L.ortho _ (L.posProj_mem f) _ (L.negProj_mem g)
  have h2 : B (L.negProj f) (L.posProj g) = 0 := by
    have h0 := L.ortho _ (L.posProj_mem g) _ (L.negProj_mem f)
    simpa [h0] using (hB.eq (L.posProj g) (L.negProj f)).symm
  conv_lhs => rw [← L.posProj_add_negProj g]
  conv_rhs => rw [← L.posProj_add_negProj f]
  simp only [toSymm_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, h1, h2]
  ring

/-- The definite inner product $\langle f, g \rangle_{\mathcal{L}} = [J_{\mathcal{L}} f, g]$
associated with `L`. -/
def decompInner (f g : H) : ℂ := B (L.toSymm f) g

theorem decompInner_def (f g : H) : L.decompInner f g = B (L.toSymm f) g := by rw [decompInner]

theorem decompInner_eq_proj (hB : B.IsSymm) (f g : H) :
    L.decompInner f g = B (L.posProj f) (L.posProj g) - B (L.negProj f) (L.negProj g) := by
  have h1 : B (L.posProj f) (L.negProj g) = 0 := L.ortho _ (L.posProj_mem f) _ (L.negProj_mem g)
  have h2 : B (L.negProj f) (L.posProj g) = 0 := by
    have h0 := L.ortho _ (L.posProj_mem g) _ (L.negProj_mem f)
    simpa [h0] using (hB.eq (L.posProj g) (L.negProj f)).symm
  rw [decompInner_def, toSymm_apply]
  conv_lhs => rhs; rw [← L.posProj_add_negProj g]
  simp only [map_sub, map_add, LinearMap.sub_apply, h1, h2]
  ring

theorem form_eq_decompInner_toSymm (f g : H) :
    B f g = L.decompInner (L.toSymm f) g := by
  rw [decompInner_def, L.toSymm_involutive]

theorem decompInner_conj (hB : B.IsSymm) (f g : H) :
    starRingEnd ℂ (L.decompInner f g) = L.decompInner g f := by
  rw [decompInner_def, hB.eq, ← L.toSymm_symm hB, decompInner_def]

theorem decompInner_self_re_nonneg (hB : B.IsSymm) (f : H) :
    0 ≤ (L.decompInner f f).re := by
  rw [L.decompInner_eq_proj hB]
  simp only [Complex.sub_re]
  have hpos : 0 ≤ (B (L.posProj f) (L.posProj f)).re := by
    by_cases hp : L.posProj f = 0
    · simp [hp]
    · exact (L.pos_pos _ (L.posProj_mem f) hp).le
  have hneg : (B (L.negProj f) (L.negProj f)).re ≤ 0 := by
    by_cases hn : L.negProj f = 0
    · simp [hn]
    · exact (L.neg_neg _ (L.negProj_mem f) hn).le
  linarith

theorem decompInner_definite (hB : B.IsSymm) {f : H} (hf : L.decompInner f f = 0) :
    f = 0 := by
  have hre : (L.decompInner f f).re = 0 := by rw [hf]; rfl
  rw [L.decompInner_eq_proj hB, Complex.sub_re] at hre
  have hpos : 0 ≤ (B (L.posProj f) (L.posProj f)).re := by
    by_cases hp : L.posProj f = 0
    · simp [hp]
    · exact (L.pos_pos _ (L.posProj_mem f) hp).le
  have hneg : (B (L.negProj f) (L.negProj f)).re ≤ 0 := by
    by_cases hn : L.negProj f = 0
    · simp [hn]
    · exact (L.neg_neg _ (L.negProj_mem f) hn).le
  have hp0 : L.posProj f = 0 := by
    by_contra hne
    have hlt := L.pos_pos _ (L.posProj_mem f) hne
    linarith
  have hn0 : L.negProj f = 0 := by
    by_contra hne
    have hlt := L.neg_neg _ (L.negProj_mem f) hne
    linarith
  rw [← L.posProj_add_negProj f, hp0, hn0, add_zero]

theorem decompInner_toSymm_left (hB : B.IsSymm) (f g : H) :
    L.decompInner (L.toSymm f) g = L.decompInner f (L.toSymm g) := by
  rw [decompInner_def, decompInner_def, L.toSymm_involutive, ← L.toSymm_symm hB,
    L.toSymm_involutive]

theorem decompInner_toSymm_toSymm (hB : B.IsSymm) (f g : H) :
    L.decompInner (L.toSymm f) (L.toSymm g) = L.decompInner f g := by
  rw [L.decompInner_toSymm_left hB, L.toSymm_involutive]

theorem decompInner_add_left (f₁ f₂ g : H) :
    L.decompInner (f₁ + f₂) g = L.decompInner f₁ g + L.decompInner f₂ g := by
  rw [decompInner_def, decompInner_def, decompInner_def, map_add, map_add, LinearMap.add_apply]

theorem decompInner_smul_left (c : ℂ) (f g : H) :
    L.decompInner (c • f) g = starRingEnd ℂ c * L.decompInner f g := by
  rw [decompInner_def, decompInner_def, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-- The pre-Hilbert norm $\|f\|_{\mathcal{L}} = \sqrt{\langle f, f \rangle_{\mathcal{L}}}$. -/
def decompNorm (f : H) : ℝ := Real.sqrt (L.decompInner f f).re

theorem decompNorm_def (f : H) : L.decompNorm f = Real.sqrt (L.decompInner f f).re := by
  rw [decompNorm]

theorem decompNorm_sq (hB : B.IsSymm) (f : H) :
    L.decompNorm f ^ 2 = (L.decompInner f f).re := by
  rw [decompNorm_def]
  exact Real.sq_sqrt (L.decompInner_self_re_nonneg hB f)

theorem decompNorm_nonneg (f : H) : 0 ≤ L.decompNorm f := by
  rw [decompNorm_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem decompNorm_toSymm (hB : B.IsSymm) (f : H) :
    L.decompNorm (L.toSymm f) = L.decompNorm f := by
  rw [decompNorm_def, L.decompInner_toSymm_toSymm hB, decompNorm_def]

theorem isNondegenerateForm_of_decomp {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (L : FundamentalDecomp B) : IsNondegenerateForm B := by
  intro f hf
  apply L.decompInner_definite hB
  rw [decompInner_def, L.toSymm_symm hB, hf]

theorem posSub_eq_ker_sub_toSymm (L : FundamentalDecomp B) :
    L.posSub = LinearMap.ker (LinearMap.id - L.toSymm) := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    toSymm_apply]
  constructor
  · intro hf
    rw [L.posProj_eq_self_of_mem hf, L.negProj_eq_zero_of_mem_pos hf, sub_zero]
  · intro hf
    have hsum := L.posProj_add_negProj f
    have hpos : (2 : ℂ) • L.posProj f = (2 : ℂ) • f := by
      calc (2 : ℂ) • L.posProj f = L.posProj f + L.posProj f := two_smul ℂ _
        _ = (L.posProj f - L.negProj f) + (L.posProj f + L.negProj f) := by abel
        _ = f + f := by rw [← hf, hsum]
        _ = (2 : ℂ) • f := (two_smul ℂ f).symm
    have heq : L.posProj f = f := smul_right_injective H (by norm_num) hpos
    rw [← heq]
    exact L.posProj_mem f

theorem negSub_eq_ker_add_toSymm (L : FundamentalDecomp B) :
    L.negSub = LinearMap.ker (LinearMap.id + L.toSymm) := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
    toSymm_apply]
  constructor
  · intro hf
    rw [L.posProj_eq_zero_of_mem_neg hf, L.negProj_eq_self_of_mem hf, zero_sub, _root_.neg_neg]
  · intro hf
    have hsum := L.posProj_add_negProj f
    have hf' : L.posProj f - L.negProj f = -f := neg_eq_iff_eq_neg.mp hf.symm
    have hneg : (2 : ℂ) • L.negProj f = (2 : ℂ) • f := by
      calc (2 : ℂ) • L.negProj f = L.negProj f + L.negProj f := two_smul ℂ _
        _ = (L.posProj f + L.negProj f) - (L.posProj f - L.negProj f) := by abel
        _ = f - (-f) := by rw [hsum, hf']
        _ = (2 : ℂ) • f := by rw [sub_neg_eq_add, two_smul]
    have heq : L.negProj f = f := smul_right_injective H (by norm_num) hneg
    rw [← heq]
    exact L.negProj_mem f

end FundamentalDecomp

/-- The pre-Hilbert space $(\mathcal{H}, \langle \cdot, \cdot \rangle_{\mathcal{L}})$ induced
by a fundamental decomposition `L : FundamentalDecomp B` of a Hermitian sesquilinear form `B`. -/
@[ext]
structure DecompSpace {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (L : FundamentalDecomp B) where
  /-- The underlying vector in `H`. -/
  val : H

namespace DecompSpace

variable {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {hB : B.IsSymm} {L : FundamentalDecomp B}

instance instAddCommGroup : AddCommGroup (DecompSpace hB L) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc u v w := by ext; exact add_assoc u.val v.val w.val
  zero_add u := by ext; exact zero_add u.val
  add_zero u := by ext; exact add_zero u.val
  nsmul_zero u := by ext; exact zero_nsmul u.val
  nsmul_succ n u := by ext; exact succ_nsmul u.val n
  zsmul_zero' u := by ext; exact zero_zsmul u.val
  zsmul_succ' n u := by ext; exact SubNegMonoid.zsmul_succ' n u.val
  zsmul_neg' n u := by ext; exact SubNegMonoid.zsmul_neg' n u.val
  sub_eq_add_neg u v := by ext; exact sub_eq_add_neg u.val v.val
  neg_add_cancel u := by ext; exact neg_add_cancel u.val
  add_comm u v := by ext; exact add_comm u.val v.val

instance instModule : Module ℂ (DecompSpace hB L) where
  smul c u := ⟨c • u.val⟩
  one_smul u := by ext; exact one_smul ℂ u.val
  mul_smul c d u := by ext; exact mul_smul c d u.val
  smul_zero c := by ext; exact smul_zero c
  smul_add c u v := by ext; exact smul_add c u.val v.val
  add_smul c d u := by ext; exact add_smul c d u.val
  zero_smul u := by ext; exact zero_smul ℂ u.val

@[simp] theorem val_zero : (0 : DecompSpace hB L).val = 0 := rfl
@[simp] theorem val_add (u v : DecompSpace hB L) : (u + v).val = u.val + v.val := rfl
@[simp] theorem val_neg (u : DecompSpace hB L) : (-u).val = -u.val := rfl
@[simp] theorem val_sub (u v : DecompSpace hB L) : (u - v).val = u.val - v.val := rfl
@[simp] theorem val_smul (c : ℂ) (u : DecompSpace hB L) : (c • u).val = c • u.val := rfl

/-- Canonical `ℂ`-linear equivalence identifying `H` with `DecompSpace hB L`. -/
def equiv : H ≃ₗ[ℂ] DecompSpace hB L where
  toFun x := ⟨x⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply (x : H) : equiv (hB := hB) (L := L) x = ⟨x⟩ := by rw [equiv]; rfl
@[simp] theorem equiv_symm_apply (u : DecompSpace hB L) :
    (equiv (hB := hB) (L := L)).symm u = u.val := by rw [equiv]; rfl

variable (hB L) in
/-- Inner product core on `DecompSpace hB L`. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (DecompSpace hB L) where
  inner u v := L.decompInner u.val v.val
  conj_inner_symm u v := L.decompInner_conj hB v.val u.val
  re_inner_nonneg u := L.decompInner_self_re_nonneg hB u.val
  definite _ hu := DecompSpace.ext (L.decompInner_definite hB hu)
  add_left u v w := L.decompInner_add_left u.val v.val w.val
  smul_left u v c := L.decompInner_smul_left c u.val v.val

/-- Local inner product space core instance for `DecompSpace hB L`. -/
local instance instDecompSpaceCore : InnerProductSpace.Core ℂ (DecompSpace hB L) :=
  innerCore hB L

instance instNormedAddCommGroup : NormedAddCommGroup (DecompSpace hB L) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore hB L)

instance instInnerProductSpace : InnerProductSpace ℂ (DecompSpace hB L) :=
  fast_instance% InnerProductSpace.ofCore (innerCore hB L).toCore

@[simp]
theorem inner_eq (u v : DecompSpace hB L) : ⟪u, v⟫_ℂ = L.decompInner u.val v.val := rfl

@[simp]
theorem norm_eq (u : DecompSpace hB L) : ‖u‖ = L.decompNorm u.val := by
  have hsq : ‖u‖ ^ 2 = (L.decompInner u.val u.val).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, inner_eq]; rfl
  rw [L.decompNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg u)]

theorem norm_sq_eq (u : DecompSpace hB L) : ‖u‖ ^ 2 = (L.decompInner u.val u.val).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, inner_eq]; rfl

/-- Fundamental symmetry as an isometric linear equivalence on `DecompSpace hB L`. -/
def symmLIE : DecompSpace hB L ≃ₗᵢ[ℂ] DecompSpace hB L where
  toFun u := ⟨L.toSymm u.val⟩
  invFun u := ⟨L.toSymm u.val⟩
  left_inv u := DecompSpace.ext (L.toSymm_involutive u.val)
  right_inv u := DecompSpace.ext (L.toSymm_involutive u.val)
  map_add' u v := by ext; simp [map_add]
  map_smul' c u := by ext; simp [map_smul]
  norm_map' u := by
    change ‖(⟨L.toSymm u.val⟩ : DecompSpace hB L)‖ = ‖u‖
    simp only [norm_eq]
    exact L.decompNorm_toSymm hB u.val

@[simp]
theorem symmLIE_apply (u : DecompSpace hB L) :
    symmLIE (hB := hB) (L := L) u = ⟨L.toSymm u.val⟩ := by rw [symmLIE]; rfl

@[simp]
theorem symmLIE_symm :
    (symmLIE (hB := hB) (L := L)).symm = symmLIE := by
  ext u; rfl

end DecompSpace

end FundamentalDecomposition

section MinkowskiExample

/-- Minkowski indefinite inner product `[f, g] = t₁ t₂ - x₁ x₂ - y₁ y₂ - z₁ z₂` on
`EuclideanSpace ℝ (Fin 4)` (`main.tex:296-301`). -/
def minkowskiForm :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun f g ↦ f 0 * g 0 - f 1 * g 1 - f 2 * g 2 - f 3 * g 3)
    (fun f₁ f₂ g ↦ by simp only [PiLp.add_apply]; ring)
    (fun c f g ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun f g₁ g₂ ↦ by simp only [PiLp.add_apply]; ring)
    (fun c f g ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem minkowskiForm_apply (f g : EuclideanSpace ℝ (Fin 4)) :
    minkowskiForm f g = f 0 * g 0 - f 1 * g 1 - f 2 * g 2 - f 3 * g 3 := by
  rw [minkowskiForm]; rfl

theorem minkowskiForm_symm (f g : EuclideanSpace ℝ (Fin 4)) :
    minkowskiForm f g = minkowskiForm g f := by
  simp only [minkowskiForm_apply]; ring

theorem minkowskiForm_indefinite :
    (∃ f : EuclideanSpace ℝ (Fin 4), 0 < minkowskiForm f f) ∧
      (∃ g : EuclideanSpace ℝ (Fin 4), minkowskiForm g g < 0) := by
  refine ⟨⟨WithLp.toLp 2 ![1, 0, 0, 0], ?_⟩, ⟨WithLp.toLp 2 ![0, 1, 0, 0], ?_⟩⟩
  · simp [minkowskiForm_apply]
  · simp [minkowskiForm_apply]

theorem minkowskiForm_nondegenerate (f : EuclideanSpace ℝ (Fin 4))
    (hf : ∀ g : EuclideanSpace ℝ (Fin 4), minkowskiForm f g = 0) : f = 0 := by
  ext i
  fin_cases i
  · have h := hf (WithLp.toLp 2 ![1, 0, 0, 0])
    simpa [minkowskiForm_apply] using h
  · have h := hf (WithLp.toLp 2 ![0, 1, 0, 0])
    simpa [minkowskiForm_apply] using h
  · have h := hf (WithLp.toLp 2 ![0, 0, 1, 0])
    simpa [minkowskiForm_apply] using h
  · have h := hf (WithLp.toLp 2 ![0, 0, 0, 1])
    simpa [minkowskiForm_apply] using h

theorem zero_lt_minkowskiForm_self_iff (f : EuclideanSpace ℝ (Fin 4)) :
    0 < minkowskiForm f f ↔ f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 < f 0 ^ 2 := by
  simp only [minkowskiForm_apply]
  constructor <;> intro h <;> nlinarith

end MinkowskiExample

end Papers.arxiv_2411_04247
