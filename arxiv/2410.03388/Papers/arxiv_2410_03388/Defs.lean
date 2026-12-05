module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Fractal $k$-Cubes, Cube Faces, and Intersection Structure Graphs

This module introduces the shared definitions and `simp` API for the formalization of
Tetenov and Drozdov, *On the intersection of fractal cubes* (`arXiv:2410.03388`), inside
`namespace Papers.arxiv_2410_03388`:
1. The unit $k$-cube `unitCube k` in `EuclideanSpace ℝ (Fin k)` and face codes `FaceCode k`.
2. Faces `faceCube α`, origin-translated faces `faceOriginCube α`, complementary faces
   `faceCompCube α`, coordinate subspaces `faceSubspace α` / `faceCompSubspace α`, and
   orthogonal projections `faceProj α` / `faceCompProj α`.
3. Partial order `FaceCode.le` ($\sqsubseteq$) and complementarity `FaceCode.compl` ($\perp$).
4. Integer digit sets `IsDigitSet n D`, contracting similarities `digitSim n d`, fractal $k$-cubes
   `fractalCube n D`, and $p$-th refinements `refinementDigit`.
5. Intersection families `interSet`, `interDigit`, `edgeDigit`, `structOp`, and the structure
   graph `structEdge` / `structReach`.
-/

open Set Metric
open scoped NNReal

namespace Papers.arxiv_2410_03388

public section

/-! ### Section 1: Face Codes, Unit Cube, Faces, Subspaces, and Projections -/

/-- The canonical lattice embedding `(Fin k → ℤ) →+ EuclideanSpace ℝ (Fin k)`. -/
@[expose] def toEuc {k : ℕ} : (Fin k → ℤ) →+ EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 (fun i ↦ (v i : ℝ))
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp] lemma toEuc_apply {k : ℕ} (v : Fin k → ℤ) (i : Fin k) :
    toEuc v i = (v i : ℝ) := rfl

lemma toEuc_injective {k : ℕ} : Function.Injective (toEuc (k := k)) := by
  intro u v huv
  ext i
  exact Int.cast_injective (congr_arg (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) huv)

@[simp] lemma toEuc_inj {k : ℕ} {u v : Fin k → ℤ} : toEuc u = toEuc v ↔ u = v :=
  toEuc_injective.eq_iff

lemma toEuc_nsmul {k : ℕ} (m : ℕ) (v : Fin k → ℤ) :
    toEuc (m • v) = (m : ℝ) • toEuc v := by
  ext i; simp

lemma toEuc_zsmul {k : ℕ} (m : ℤ) (v : Fin k → ℤ) :
    toEuc (m • v) = (m : ℝ) • toEuc v := by
  ext i; simp

/-- A face code $\bm{\alpha} \in A_k = \{-1, 0, 1\}^k$. -/
@[ext] structure FaceCode (k : ℕ) where
  /-- Coordinate vector in $\{-1, 0, 1\}^k$. -/
  val : Fin k → ℤ
  /-- Each coordinate belongs to $\{-1, 0, 1\}$. -/
  prop : ∀ i : Fin k, val i = -1 ∨ val i = 0 ∨ val i = 1
  deriving DecidableEq

/-- Embed a face code into `EuclideanSpace ℝ (Fin k)`. -/
@[expose] def FaceCode.toVec {k : ℕ} (α : FaceCode k) : EuclideanSpace ℝ (Fin k) :=
  toEuc α.val

@[simp] lemma FaceCode.toVec_apply {k : ℕ} (α : FaceCode k) (i : Fin k) :
    α.toVec i = (α.val i : ℝ) := rfl

lemma FaceCode.toVec_injective {k : ℕ} : Function.Injective (FaceCode.toVec (k := k)) := by
  intro α β h
  ext i
  exact Int.cast_injective (congr_arg (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) h)

instance {k : ℕ} : Zero (FaceCode k) where
  zero := ⟨0, fun _ ↦ Or.inr (Or.inl rfl)⟩

@[simp] lemma FaceCode.zero_val {k : ℕ} (i : Fin k) : (0 : FaceCode k).val i = 0 := rfl

@[simp] lemma FaceCode.toVec_zero {k : ℕ} : (0 : FaceCode k).toVec = 0 := by
  ext i; simp

instance {k : ℕ} : Neg (FaceCode k) where
  neg α := ⟨-α.val, fun i ↦ by
    rcases α.prop i with h | h | h
    · exact Or.inr (Or.inr (by simp [h]))
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inl (by simp [h])⟩

@[simp] lemma FaceCode.neg_val {k : ℕ} (α : FaceCode k) (i : Fin k) :
    (-α).val i = -α.val i := rfl

@[simp] lemma FaceCode.toVec_neg {k : ℕ} (α : FaceCode k) : (-α).toVec = -α.toVec := by
  ext i; simp

lemma FaceCode.neg_neg' {k : ℕ} (α : FaceCode k) : - -α = α := by
  ext i; simp

private def sign3ToInt : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

private def intToSign3 (z : ℤ) : Fin 3 :=
  if z = -1 then 0 else if z = 0 then 1 else 2

private lemma sign3ToInt_prop (s : Fin 3) :
    sign3ToInt s = -1 ∨ sign3ToInt s = 0 ∨ sign3ToInt s = 1 := by
  fin_cases s <;> simp [sign3ToInt]

private lemma intToSign3_sign3ToInt (s : Fin 3) : intToSign3 (sign3ToInt s) = s := by
  fin_cases s <;> rfl

private lemma sign3ToInt_intToSign3 {z : ℤ} (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    sign3ToInt (intToSign3 z) = z := by
  rcases hz with rfl | rfl | rfl <;> rfl

/-- Explicit equivalence between `FaceCode k` and `Fin k → Fin 3`. -/
def faceCodeEquivFin3 (k : ℕ) : FaceCode k ≃ (Fin k → Fin 3) where
  toFun α i := intToSign3 (α.val i)
  invFun f := ⟨fun i ↦ sign3ToInt (f i), fun i ↦ sign3ToInt_prop (f i)⟩
  left_inv α := by ext i; exact sign3ToInt_intToSign3 (α.prop i)
  right_inv f := by funext i; exact intToSign3_sign3ToInt (f i)

instance {k : ℕ} : Fintype (FaceCode k) :=
  Fintype.ofEquiv (Fin k → Fin 3) (faceCodeEquivFin3 k).symm

/-- The unit $k$-cube $P^k = [0, 1]^k \subseteq \mathbb{R}^k$. -/
def unitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i : Fin k, x i ∈ Icc (0 : ℝ) 1}

lemma unitCube_def (k : ℕ) :
    unitCube k = {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, x i ∈ Icc (0 : ℝ) 1} := by
  unfold unitCube; rfl

@[simp] lemma mem_unitCube_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ unitCube k ↔ ∀ i : Fin k, x i ∈ Icc (0 : ℝ) 1 := by
  unfold unitCube; rfl

/-- The center $c = (1/2, \dots, 1/2)$ of $P^k$. -/
noncomputable def cubeCenter (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))

@[simp] lemma cubeCenter_apply {k : ℕ} (i : Fin k) : cubeCenter k i = 1 / 2 := by
  unfold cubeCenter; rfl

/-- The face $P_{\bm{\alpha}}$ corresponding to $\bm{\alpha} \in A_k$. -/
def faceCube {k : ℕ} (α : FaceCode k) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x ∈ unitCube k | ∀ i : Fin k, (α.val i = 1 → x i = 1) ∧ (α.val i = -1 → x i = 0)}

lemma faceCube_def {k : ℕ} (α : FaceCode k) :
    faceCube α =
      {x ∈ unitCube k | ∀ i : Fin k, (α.val i = 1 → x i = 1) ∧ (α.val i = -1 → x i = 0)} := by
  unfold faceCube; rfl

@[simp] lemma mem_faceCube_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ faceCube α ↔
      x ∈ unitCube k ∧ ∀ i : Fin k, (α.val i = 1 → x i = 1) ∧ (α.val i = -1 → x i = 0) := by
  unfold faceCube; rfl

/-- Zero coordinate index set $J_{\bm{\alpha}} = \{i : \alpha_i = 0\}$. -/
def faceIdx {k : ℕ} (α : FaceCode k) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ α.val i = 0

@[simp] lemma mem_faceIdx_iff {k : ℕ} {α : FaceCode k} {i : Fin k} :
    i ∈ faceIdx α ↔ α.val i = 0 := by
  simp [faceIdx]

/-- Nonzero coordinate index set $J'_{\bm{\alpha}} = \{i : |\alpha_i| = 1\}$. -/
def faceCompIdx {k : ℕ} (α : FaceCode k) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ α.val i ≠ 0

@[simp] lemma mem_faceCompIdx_iff {k : ℕ} {α : FaceCode k} {i : Fin k} :
    i ∈ faceCompIdx α ↔ α.val i ≠ 0 := by
  simp [faceCompIdx]

/-- The weight $|\bm{\alpha}| = \sum_{i=1}^k |\alpha_i| = \# J'_{\bm{\alpha}}$. -/
def faceWeight {k : ℕ} (α : FaceCode k) : ℕ :=
  (faceCompIdx α).card

lemma faceWeight_def {k : ℕ} (α : FaceCode k) : faceWeight α = (faceCompIdx α).card := by
  unfold faceWeight; rfl

/-- The linear subspace $E_{\bm{\alpha}} = \mathrm{span}\{e_i : i \in J_{\bm{\alpha}}\}$. -/
def faceSubspace {k : ℕ} (α : FaceCode k) : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
  { carrier := {x | ∀ i : Fin k, α.val i ≠ 0 → x i = 0}
    add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
    zero_mem' := fun _ _ ↦ rfl
    smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }

@[simp] lemma mem_faceSubspace_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ faceSubspace α ↔ ∀ i : Fin k, α.val i ≠ 0 → x i = 0 := by
  unfold faceSubspace; rfl

/-- Complementary subspace $E'_{\bm{\alpha}} = \mathrm{span}\{e_i : i \in J'_{\bm{\alpha}}\}$. -/
def faceCompSubspace {k : ℕ} (α : FaceCode k) : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
  { carrier := {x | ∀ i : Fin k, α.val i = 0 → x i = 0}
    add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
    zero_mem' := fun _ _ ↦ rfl
    smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }

@[simp] lemma mem_faceCompSubspace_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ faceCompSubspace α ↔ ∀ i : Fin k, α.val i = 0 → x i = 0 := by
  unfold faceCompSubspace; rfl

/-- The orthogonal projection $\mathrm{pr}_{\bm{\alpha}} : \mathbb{R}^k \to E_{\bm{\alpha}}$. -/
noncomputable def faceProj {k : ℕ} (α : FaceCode k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if α.val i = 0 then x i else 0)
      map_add' := fun x y ↦ by ext i; by_cases h : α.val i = 0 <;> simp [h]
      map_smul' := fun c x ↦ by ext i; by_cases h : α.val i = 0 <;> simp [h] }

@[simp] lemma faceProj_apply {k : ℕ} (α : FaceCode k) (x : EuclideanSpace ℝ (Fin k))
    (i : Fin k) :
    faceProj α x i = if α.val i = 0 then x i else 0 := by
  unfold faceProj; rfl

/-- The orthogonal projection $\mathrm{pr}'_{\bm{\alpha}} : \mathbb{R}^k \to
E'_{\bm{\alpha}}$. -/
noncomputable def faceCompProj {k : ℕ} (α : FaceCode k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if α.val i = 0 then 0 else x i)
      map_add' := fun x y ↦ by ext i; by_cases h : α.val i = 0 <;> simp [h]
      map_smul' := fun c x ↦ by ext i; by_cases h : α.val i = 0 <;> simp [h] }

@[simp] lemma faceCompProj_apply {k : ℕ} (α : FaceCode k) (x : EuclideanSpace ℝ (Fin k))
    (i : Fin k) :
    faceCompProj α x i = if α.val i = 0 then 0 else x i := by
  unfold faceCompProj; rfl

/-- Integer lattice version of $\mathrm{pr}_{\bm{\alpha}}$. -/
@[expose] def faceProjInt {k : ℕ} (α : FaceCode k) (v : Fin k → ℤ) : Fin k → ℤ :=
  fun i ↦ if α.val i = 0 then v i else 0

/-- Integer lattice version of $\mathrm{pr}'_{\bm{\alpha}}$. -/
@[expose] def faceCompProjInt {k : ℕ} (α : FaceCode k) (v : Fin k → ℤ) : Fin k → ℤ :=
  fun i ↦ if α.val i = 0 then 0 else v i

@[simp] lemma toEuc_faceProjInt {k : ℕ} (α : FaceCode k) (v : Fin k → ℤ) :
    toEuc (faceProjInt α v) = faceProj α (toEuc v) := by
  ext i; by_cases h : α.val i = 0 <;> simp [faceProjInt, h]

@[simp] lemma toEuc_faceCompProjInt {k : ℕ} (α : FaceCode k) (v : Fin k → ℤ) :
    toEuc (faceCompProjInt α v) = faceCompProj α (toEuc v) := by
  ext i; by_cases h : α.val i = 0 <;> simp [faceCompProjInt, h]

/-- The face $P^0_{\bm{\alpha}} = P^k \cap E_{\bm{\alpha}}$ containing the origin. -/
def faceOriginCube {k : ℕ} (α : FaceCode k) : Set (EuclideanSpace ℝ (Fin k)) :=
  unitCube k ∩ (faceSubspace α : Set (EuclideanSpace ℝ (Fin k)))

lemma faceOriginCube_def {k : ℕ} (α : FaceCode k) :
    faceOriginCube α = unitCube k ∩ (faceSubspace α : Set (EuclideanSpace ℝ (Fin k))) := by
  unfold faceOriginCube; rfl

@[simp] lemma mem_faceOriginCube_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ faceOriginCube α ↔ x ∈ unitCube k ∧ ∀ i : Fin k, α.val i ≠ 0 → x i = 0 := by
  unfold faceOriginCube; rfl

/-- The complementary face $P'_{\bm{\alpha}} = P^k \cap E'_{\bm{\alpha}}$. -/
def faceCompCube {k : ℕ} (α : FaceCode k) : Set (EuclideanSpace ℝ (Fin k)) :=
  unitCube k ∩ (faceCompSubspace α : Set (EuclideanSpace ℝ (Fin k)))

lemma faceCompCube_def {k : ℕ} (α : FaceCode k) :
    faceCompCube α = unitCube k ∩ (faceCompSubspace α : Set (EuclideanSpace ℝ (Fin k))) := by
  unfold faceCompCube; rfl

@[simp] lemma mem_faceCompCube_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ faceCompCube α ↔ x ∈ unitCube k ∧ ∀ i : Fin k, α.val i = 0 → x i = 0 := by
  unfold faceCompCube; rfl

/-- The translation shift $\bm{\alpha}^0$ with entries $\alpha_i^0 = \max(\alpha_i, 0)$. -/
@[expose] def faceShiftInt {k : ℕ} (α : FaceCode k) : Fin k → ℤ :=
  fun i ↦ max (α.val i) 0

/-- The Euclidean translation vector $\bm{\alpha}^0 \in \{0, 1\}^k$. -/
@[expose] def faceShift {k : ℕ} (α : FaceCode k) : EuclideanSpace ℝ (Fin k) :=
  toEuc (faceShiftInt α)

@[simp] lemma faceShift_apply {k : ℕ} (α : FaceCode k) (i : Fin k) :
    faceShift α i = ((max (α.val i) 0 : ℤ) : ℝ) := rfl

/-- The face partial order $\bm{\alpha} \sqsubseteq \bm{\beta}$: $\forall i \in J'_{\bm{\alpha}},
\alpha_i = \beta_i$. -/
def FaceCode.le {k : ℕ} (α β : FaceCode k) : Prop :=
  ∀ i : Fin k, α.val i ≠ 0 → α.val i = β.val i

instance {k : ℕ} : LE (FaceCode k) where
  le := FaceCode.le

lemma FaceCode.le_def {k : ℕ} (α β : FaceCode k) :
    (α ≤ β) = ∀ i : Fin k, α.val i ≠ 0 → α.val i = β.val i := by
  change FaceCode.le α β = _
  unfold FaceCode.le; rfl

@[simp] lemma FaceCode.le_iff {k : ℕ} {α β : FaceCode k} :
    α ≤ β ↔ ∀ i : Fin k, α.val i ≠ 0 → α.val i = β.val i := by
  change FaceCode.le α β ↔ _
  unfold FaceCode.le; rfl

instance {k : ℕ} (α β : FaceCode k) : Decidable (α ≤ β) :=
  decidable_of_iff (∀ i : Fin k, α.val i ≠ 0 → α.val i = β.val i) FaceCode.le_iff.symm

/-- Complementarity $\bm{\alpha} \perp \bm{\beta}$: $J'_{\bm{\alpha}} \cap J'_{\bm{\beta}} =
\emptyset$. -/
def FaceCode.compl {k : ℕ} (α β : FaceCode k) : Prop :=
  Disjoint (faceCompIdx α) (faceCompIdx β)

lemma FaceCode.compl_def {k : ℕ} (α β : FaceCode k) :
    α.compl β = Disjoint (faceCompIdx α) (faceCompIdx β) := by
  unfold FaceCode.compl; rfl

@[simp] lemma FaceCode.compl_iff {k : ℕ} {α β : FaceCode k} :
    α.compl β ↔ ∀ i : Fin k, α.val i = 0 ∨ β.val i = 0 := by
  simp only [FaceCode.compl, Finset.disjoint_left, mem_faceCompIdx_iff]
  constructor
  · intro h i
    by_cases ha : α.val i = 0
    · exact Or.inl ha
    · exact Or.inr (not_not.mp (h ha))
  · intro h i ha hb
    rcases h i with h0 | h0
    · exact ha h0
    · exact hb h0

instance {k : ℕ} (α β : FaceCode k) : Decidable (α.compl β) :=
  decidable_of_iff (∀ i : Fin k, α.val i = 0 ∨ β.val i = 0) FaceCode.compl_iff.symm

/-- Sum of complementary face codes $\bm{\alpha} + \bm{\beta}$. -/
def FaceCode.addOfCompl {k : ℕ} {α β : FaceCode k} (h : α.compl β) : FaceCode k where
  val := α.val + β.val
  prop i := by
    rcases FaceCode.compl_iff.mp h i with ha | hb
    · simpa [ha] using β.prop i
    · simpa [hb] using α.prop i

@[simp] lemma FaceCode.addOfCompl_val {k : ℕ} {α β : FaceCode k} (h : α.compl β) (i : Fin k) :
    (α.addOfCompl h).val i = α.val i + β.val i := by
  unfold FaceCode.addOfCompl; rfl

@[simp] lemma FaceCode.toVec_addOfCompl {k : ℕ} {α β : FaceCode k} (h : α.compl β) :
    (α.addOfCompl h).toVec = α.toVec + β.toVec := by
  ext i; simp

/-- The set $A_{\bm{\alpha}} = \{\bm{\beta} \in A_k : \bm{\alpha} \perp \bm{\beta}\}$. -/
def FaceCode.compSet {k : ℕ} (α : FaceCode k) : Finset (FaceCode k) :=
  Finset.univ.filter fun β ↦ α.compl β

@[simp] lemma FaceCode.mem_compSet_iff {k : ℕ} {α β : FaceCode k} :
    β ∈ α.compSet ↔ α.compl β := by
  simp [FaceCode.compSet]

/-! ### Section 2: Digit Sets, Contracting Similarities, and Fractal $k$-Cubes -/

/-- A digit set of order $n$ in dimension $k$ is a finite set $D \subseteq \{0, \dots, n-1\}^k$.
-/
def IsDigitSet {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) : Prop :=
  ∀ d ∈ D, ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ)

lemma isDigitSet_def {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) :
    IsDigitSet n D = ∀ d ∈ D, ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ) := by
  unfold IsDigitSet; rfl

@[simp] lemma isDigitSet_iff {k : ℕ} {n : ℕ} {D : Finset (Fin k → ℤ)} :
    IsDigitSet n D ↔ ∀ d ∈ D, ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ) := by
  unfold IsDigitSet; rfl

/-- The full digit box $I^k = \{0, 1, \dots, n-1\}^k$. -/
def fullDigitSet (k n : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) n)

@[simp] lemma mem_fullDigitSet_iff {k n : ℕ} {d : Fin k → ℤ} :
    d ∈ fullDigitSet k n ↔ ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ) := by
  simp [fullDigitSet]

lemma isDigitSet_fullDigitSet (k n : ℕ) : IsDigitSet n (fullDigitSet k n) :=
  fun _ hd ↦ mem_fullDigitSet_iff.mp hd

/-- The contracting similarity $S_d(x) = \frac{1}{n}(x + d)$ on `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def digitSim {k : ℕ} (n : ℕ) (d : Fin k → ℤ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  (n : ℝ)⁻¹ • (x + toEuc d)

lemma digitSim_def {k : ℕ} (n : ℕ) (d : Fin k → ℤ) :
    digitSim n d = fun x : EuclideanSpace ℝ (Fin k) ↦ (n : ℝ)⁻¹ • (x + toEuc d) := by
  unfold digitSim; rfl

@[simp] lemma digitSim_apply {k : ℕ} (n : ℕ) (d : Fin k → ℤ)
    (x : EuclideanSpace ℝ (Fin k)) :
    digitSim n d x = (n : ℝ)⁻¹ • (x + toEuc d) := by
  unfold digitSim; rfl

theorem isContractingSimilarity_digitSim {k n : ℕ} (hn : 2 ≤ n) (d : Fin k → ℤ) :
    Dynamics.IsContractingSimilarity ((n : ℝ)⁻¹) (digitSim n d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  refine ⟨inv_pos.mpr hn_pos, inv_lt_one_of_one_lt₀ hn_gt_one, fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, digitSim_apply, digitSim_apply,
    show (n : ℝ)⁻¹ • (x + toEuc d) - (n : ℝ)⁻¹ • (y + toEuc d) = (n : ℝ)⁻¹ • (x - y) by
      rw [← smul_sub, add_sub_add_right_eq_sub],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]

theorem bijective_digitSim {k n : ℕ} (hn : 2 ≤ n) (d : Fin k → ℤ) :
    Function.Bijective (digitSim n d) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(n : ℝ) • y - toEuc d, ?_⟩⟩
  · have h1 := congr_arg ((n : ℝ) • ·) hxy
    simp only [digitSim_apply, smul_smul, mul_inv_cancel₀ hn_ne, one_smul] at h1
    exact add_right_cancel h1
  · simp [digitSim_apply, smul_smul, inv_mul_cancel₀ hn_ne]

theorem digitSim_mapsTo_unitCube {k n : ℕ} (hn : 2 ≤ n) {d : Fin k → ℤ}
    (hd : ∀ i : Fin k, 0 ≤ d i ∧ d i < (n : ℤ)) :
    MapsTo (digitSim n d) (unitCube k) (unitCube k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  intro x hx i
  have hxi := mem_unitCube_iff.mp hx i
  have hdi0 : (0 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast (hd i).1
  have hdi1 : (d i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (hd i).2
  simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul, mem_Icc]
  exact ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (add_nonneg hxi.1 hdi0),
    (inv_mul_le_iff₀ hn_pos).mpr (by linarith [hxi.2])⟩

/-- The fractal $k$-cube $K_D$ of order $n \ge 2$ generated by a digit set $D$, defined as the
Hutchinson–Barnsley attractor when $2 \le n$ and $D$ is nonempty, and $\emptyset$ otherwise. -/
noncomputable def fractalCube {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  by
    classical
    exact if h : 2 ≤ n ∧ D.Nonempty then
      @Dynamics.IsHyperbolicIFSWith.attractor D (EuclideanSpace ℝ (Fin k)) _ _ _ _
        ⟨⟨h.2.choose, h.2.choose_spec⟩⟩ _ _
        (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
          (fun d : D ↦ isContractingSimilarity_digitSim h.1 d.1))
    else ∅

lemma fractalCube_empty {k n : ℕ} : fractalCube n (∅ : Finset (Fin k → ℤ)) = ∅ := by
  simp [fractalCube]

theorem fractalCube_nonempty_iff {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)} :
    (fractalCube n D).Nonempty ↔ D.Nonempty := by
  classical
  by_cases hD : D.Nonempty
  · let _ : Nonempty D := ⟨⟨hD.choose, hD.choose_spec⟩⟩
    rw [fractalCube, dite_eq_left ⟨hn, hD⟩]
    exact ⟨fun _ ↦ hD, fun _ ↦
      @TopologicalSpace.NonemptyCompacts.nonempty _ _
        (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
          (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)).attractor⟩
  · simp [fractalCube, hD]

theorem isCompact_fractalCube {k n : ℕ} (D : Finset (Fin k → ℤ)) :
    IsCompact (fractalCube n D) := by
  classical
  by_cases h : 2 ≤ n ∧ D.Nonempty
  · rw [fractalCube, dite_eq_left h]
    exact TopologicalSpace.NonemptyCompacts.isCompact _
  · simp [fractalCube, h]

theorem fractalCube_eq_biUnion {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ)) :
    fractalCube n D = ⋃ d ∈ D, digitSim n d '' fractalCube n D := by
  classical
  by_cases hD : D.Nonempty
  · let _ : Nonempty D := ⟨⟨hD.choose, hD.choose_spec⟩⟩
    have hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
      (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)
    have hK : (⋃ d : D, digitSim n d.1 '' (hhyp.attractor : Set (EuclideanSpace ℝ (Fin k)))) =
        (hhyp.attractor : Set (EuclideanSpace ℝ (Fin k))) := by
      rw [hhyp.attractor_eq]
      exact Dynamics.iUnion_image_attractor hhyp.isHyperbolicIFS
    rw [fractalCube, dite_eq_left ⟨hn, hD⟩]
    conv_lhs => rw [← hK]
    ext x
    simp
  · simp [fractalCube, hD]

theorem eq_fractalCube_of_isCompact_fixed {k n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin k → ℤ)} {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK_comp : IsCompact K) (hK_ne : D.Nonempty → K.Nonempty)
    (hK_eq : K = ⋃ d ∈ D, digitSim n d '' K) :
    K = fractalCube n D := by
  classical
  by_cases hD : D.Nonempty
  · let _ : Nonempty D := ⟨⟨hD.choose, hD.choose_spec⟩⟩
    have hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
      (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)
    let Knc : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin k)) :=
      ⟨⟨K, hK_comp⟩, hK_ne hD⟩
    have hfix : (⋃ d : D, digitSim n d.1 '' (Knc : Set (EuclideanSpace ℝ (Fin k)))) =
        (Knc : Set (EuclideanSpace ℝ (Fin k))) := by
      change (⋃ d : D, digitSim n d.1 '' K) = K
      conv_rhs => rw [hK_eq]
      ext x
      simp
    have heq := Dynamics.eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS hfix
    have hK_eq_attr : K = (hhyp.attractor : Set (EuclideanSpace ℝ (Fin k))) := by
      have h1 := congr_arg SetLike.coe heq
      simpa [Knc, hhyp.attractor_eq] using h1
    rw [fractalCube, dite_eq_left ⟨hn, hD⟩]
    exact hK_eq_attr
  · simp only [Finset.not_nonempty_iff_eq_empty] at hD
    subst hD
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hK_eq
    simpa [fractalCube_empty] using hK_eq

theorem fractalCube_subset_unitCube {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) :
    fractalCube n D ⊆ unitCube k := by
  classical
  by_cases hne : D.Nonempty
  · let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
      (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)
    have hP_closed : IsClosed (unitCube k) := by
      have h_eq : unitCube k = ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹'
          Icc (0 : ℝ) 1 := by
        ext x; simp [mem_unitCube_iff]
      rw [h_eq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    have hP_ne : (unitCube k).Nonempty := ⟨0, mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    have hsub := Dynamics.attractor_subset_of_mapsTo hhyp.isHyperbolicIFS hP_closed hP_ne
      fun d ↦ digitSim_mapsTo_unitCube hn (hD d.1 d.2)
    rw [fractalCube, dite_eq_left ⟨hn, hne⟩, hhyp.attractor_eq]
    exact hsub
  · simp [fractalCube, hne]

/-- One-step set-level Hutchinson operator $T_D(A) = \bigcup_{d \in D} S_d(A)$. -/
noncomputable def digitOp {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ))
    (A : Set (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k)) :=
  ⋃ d ∈ D, digitSim n d '' A

lemma digitOp_def {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ)) :
    digitOp n D = fun A ↦ ⋃ d ∈ D, digitSim n d '' A := by
  unfold digitOp; rfl

@[simp] lemma digitOp_apply {k : ℕ} (n : ℕ) (D : Finset (Fin k → ℤ))
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    digitOp n D A = ⋃ d ∈ D, digitSim n d '' A := by
  unfold digitOp; rfl

lemma digitOp_mono {k n : ℕ} {D : Finset (Fin k → ℤ)} : Monotone (digitOp n D) :=
  fun _ _ hAB ↦ iUnion₂_mono fun _ _ ↦ image_mono hAB

lemma digitOp_fractalCube {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ)) :
    digitOp n D (fractalCube n D) = fractalCube n D :=
  (fractalCube_eq_biUnion hn D).symm

/-- Word composition $S_{d_0} \circ \dots \circ S_{d_{p-1}}$ for `w : List (Fin k → ℤ)`. -/
noncomputable def digitWordMap {k : ℕ} (n : ℕ) (w : List (Fin k → ℤ)) :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
  Dynamics.wordMap (digitSim n) w

@[simp] lemma digitWordMap_nil {k : ℕ} (n : ℕ) :
    digitWordMap n ([] : List (Fin k → ℤ)) = id := by
  unfold digitWordMap; rfl

@[simp] lemma digitWordMap_cons {k : ℕ} (n : ℕ) (d : Fin k → ℤ) (w : List (Fin k → ℤ)) :
    digitWordMap n (d :: w) = digitSim n d ∘ digitWordMap n w := by
  unfold digitWordMap; rfl

lemma digitOp_iterate_eq_biUnion_wordMap {k n : ℕ} (D : Finset (Fin k → ℤ)) (p : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    (digitOp n D)^[p] A =
      ⋃ (w : List (Fin k → ℤ)) (_ : w.length = p ∧ ∀ d ∈ w, d ∈ D), digitWordMap n w '' A := by
  induction p generalizing A with
  | zero =>
    ext x
    simp [List.length_eq_zero_iff]
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    simp only [digitOp_apply, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨d, hd, y, ⟨w, ⟨hwlen, hwD⟩, z, hzA, rfl⟩, rfl⟩
      refine ⟨d :: w, ⟨by simp [hwlen], ?_⟩, z, hzA, rfl⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hd
      · exact hwD u hu
    · rintro ⟨w, ⟨hwlen, hwD⟩, z, hzA, rfl⟩
      cases w with
      | nil => simp at hwlen
      | cons d u =>
        refine ⟨d, hwD d List.mem_cons_self, digitWordMap n u z, ?_, rfl⟩
        exact ⟨u, ⟨Nat.succ.inj hwlen, fun v hv ↦ hwD v (List.mem_cons_of_mem d hv)⟩,
          z, hzA, rfl⟩

theorem fractalCube_eq_iInter_digitOp {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) :
    fractalCube n D = ⋂ p : ℕ, (digitOp n D)^[p] (unitCube k) := by
  by_cases hne : D.Nonempty
  · have hsub_unit : fractalCube n D ⊆ unitCube k := fractalCube_subset_unitCube hn hD
    have hK_fixed : ∀ p : ℕ, (digitOp n D)^[p] (fractalCube n D) = fractalCube n D := by
      intro p
      induction p with
      | zero => rfl
      | succ p ih => rw [Function.iterate_succ_apply', ih, digitOp_fractalCube hn D]
    refine Subset.antisymm ?_ ?_
    · refine subset_iInter fun p ↦ ?_
      rw [← hK_fixed p]
      exact (digitOp_mono (D := D)).iterate p hsub_unit
    · intro x hx
      have hcomp : IsCompact (fractalCube n D) := isCompact_fractalCube D
      have hcl : IsClosed (fractalCube n D) := hcomp.isClosed
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hdiam_unit : Bornology.IsBounded (unitCube k) := by
        refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt k, fun y hy ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        calc ∑ i : Fin k, ‖y i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hyi := mem_unitCube_iff.mp hy i
              rw [Real.norm_of_nonneg hyi.1]
              nlinarith [hyi.1, hyi.2]
          _ = k := by simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_inv_lt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
      obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / (Metric.diam (unitCube k) + 1)
        by exact div_pos hε (add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one)) hn_inv_lt
      have hx_p := mem_iInter.mp hx p
      rw [digitOp_iterate_eq_biUnion_wordMap] at hx_p
      obtain ⟨w, ⟨hwlen, hwD⟩, y, hyP, rfl⟩ := mem_iUnion₂.mp hx_p
      obtain ⟨z₀, hz₀⟩ := (fractalCube_nonempty_iff hn).mpr hne
      have hz_mem : digitWordMap n w z₀ ∈ fractalCube n D := by
        rw [← hK_fixed p, digitOp_iterate_eq_biUnion_wordMap]
        exact mem_iUnion₂.mpr ⟨w, ⟨hwlen, hwD⟩, z₀, hz₀, rfl⟩
      refine ⟨digitWordMap n w z₀, hz_mem, ?_⟩
      have hdist_word : ∀ (u : List (Fin k → ℤ)) (a b : EuclideanSpace ℝ (Fin k)),
          dist (digitWordMap n u a) (digitWordMap n u b) =
            ((n : ℝ)⁻¹) ^ u.length * dist a b := by
        intro u a b
        induction u with
        | nil => simp
        | cons d u ih =>
          simp only [digitWordMap_cons, Function.comp_apply, List.length_cons, pow_succ']
          rw [(isContractingSimilarity_digitSim hn d).dist_eq, ih, mul_assoc]
      rw [hdist_word, hwlen]
      have hyz : dist y z₀ ≤ Metric.diam (unitCube k) :=
        Metric.dist_le_diam_of_mem hdiam_unit hyP (hsub_unit hz₀)
      calc ((n : ℝ)⁻¹) ^ p * dist y z₀
          ≤ ((n : ℝ)⁻¹) ^ p * (Metric.diam (unitCube k) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (inv_nonneg.mpr hn_pos.le) p)
        _ < (ε / (Metric.diam (unitCube k) + 1)) * (Metric.diam (unitCube k) + 1) :=
            mul_lt_mul_of_pos_right hp (add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one)
        _ = ε := div_mul_cancel₀ _ (by linarith [Metric.diam_nonneg (s := unitCube k)])
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [fractalCube_empty]
    refine Subset.antisymm (empty_subset _) ?_
    refine (iInter_subset (fun p ↦ (digitOp n (∅ : Finset (Fin k → ℤ)))^[p] (unitCube k)) 1).trans
      ?_
    simp

/-- Refinement word digit: $\sum_{j=0}^{p-1} n^{p-1-j} d_j$. -/
@[expose] def refinementWordDigit {k : ℕ} (n p : ℕ) (w : Fin p → Fin k → ℤ) : Fin k → ℤ :=
  ∑ j : Fin p, ((n : ℤ) ^ (p - 1 - j.1)) • w j

/-- The $p$-th refinement digit set $D^{(p)}$. -/
def refinementDigitSet {k : ℕ} (n p : ℕ) (D : Finset (Fin k → ℤ)) : Finset (Fin k → ℤ) :=
  by
    classical
    exact (Fintype.piFinset fun _ : Fin p ↦ D).image (refinementWordDigit n p)

lemma mem_refinementDigitSet_iff {k n p : ℕ} {D : Finset (Fin k → ℤ)} {d : Fin k → ℤ} :
    d ∈ refinementDigitSet n p D ↔
      ∃ w : Fin p → Fin k → ℤ, (∀ j : Fin p, w j ∈ D) ∧ refinementWordDigit n p w = d := by
  classical
  simp [refinementDigitSet]

/-! ### Section 3: Intersections, Digit Sets $G_{\bm{\alpha}}$, $G_{\bm{\alpha}\bm{\beta}}$, and
Structure Graph -/

/-- The intersection family $F_{\bm{\alpha}} = K_1 \cap (K_2 + \bm{\alpha})$ for $\bm{\alpha} \in
A_k$. -/
noncomputable def interSet {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  fractalCube n D₁ ∩ ((· + α.toVec) '' fractalCube n D₂)

lemma interSet_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    interSet n D₁ D₂ α = fractalCube n D₁ ∩ ((· + α.toVec) '' fractalCube n D₂) := by
  unfold interSet; rfl

@[simp] lemma mem_interSet_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α : FaceCode k}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ interSet n D₁ D₂ α ↔ x ∈ fractalCube n D₁ ∧ x - α.toVec ∈ fractalCube n D₂ := by
  simp only [interSet, mem_inter_iff, mem_image]
  constructor
  · rintro ⟨hx₁, y, hy₂, rfl⟩
    exact ⟨hx₁, by simpa using hy₂⟩
  · rintro ⟨hx₁, hx₂⟩
    exact ⟨hx₁, x - α.toVec, hx₂, sub_add_cancel x α.toVec⟩

/-- The intersection digit set $G_{\bm{\alpha}\bm{\beta}} = D_1 \cap (D_2 + n\bm{\alpha} -
\bm{\beta})$. -/
def edgeDigit {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    Finset (Fin k → ℤ) :=
  by
    classical
    exact D₁.filter fun d ↦ d - (n : ℤ) • α.val + β.val ∈ D₂

lemma edgeDigit_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    edgeDigit n D₁ D₂ α β =
      by classical exact D₁.filter fun d ↦ d - (n : ℤ) • α.val + β.val ∈ D₂ := by
  unfold edgeDigit; rfl

@[simp] lemma mem_edgeDigit_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    {d : Fin k → ℤ} :
    d ∈ edgeDigit n D₁ D₂ α β ↔ d ∈ D₁ ∧ d - (n : ℤ) • α.val + β.val ∈ D₂ := by
  classical
  simp [edgeDigit]

/-- The diagonal intersection digit set $G_{\bm{\alpha}} = D_1 \cap (D_2 + (n-1)\bm{\alpha})$. -/
def interDigit {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    Finset (Fin k → ℤ) :=
  edgeDigit n D₁ D₂ α α

lemma interDigit_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    interDigit n D₁ D₂ α = edgeDigit n D₁ D₂ α α := by
  unfold interDigit; rfl

@[simp] lemma mem_interDigit_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α : FaceCode k}
    {d : Fin k → ℤ} :
    d ∈ interDigit n D₁ D₂ α ↔ d ∈ D₁ ∧ d - ((n : ℤ) - 1) • α.val ∈ D₂ := by
  rw [interDigit_def, mem_edgeDigit_iff]
  have hvec : d - (n : ℤ) • α.val + α.val = d - ((n : ℤ) - 1) • α.val := by
    ext i; simp; ring
  rw [hvec]

/-- The graph-directed operator $T_{\bm{\alpha}\bm{\beta}}(X) = \frac{1}{n}(X +
G_{\bm{\alpha}\bm{\beta}})$. -/
noncomputable def structOp {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k)
    (X : Set (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k)) :=
  ⋃ g ∈ edgeDigit n D₁ D₂ α β, digitSim n g '' X

lemma structOp_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    structOp n D₁ D₂ α β = fun X ↦ ⋃ g ∈ edgeDigit n D₁ D₂ α β, digitSim n g '' X := by
  unfold structOp; rfl

@[simp] lemma structOp_apply {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k)
    (X : Set (EuclideanSpace ℝ (Fin k))) :
    structOp n D₁ D₂ α β X = ⋃ g ∈ edgeDigit n D₁ D₂ α β, digitSim n g '' X := by
  unfold structOp; rfl

/-- Directed edge in the reduced structure graph $\Gamma_\Sigma$: $\bm{\alpha} \sqsubseteq
\bm{\beta}$, $G_{\bm{\alpha}\bm{\beta}} \ne \emptyset$, and $F_{\bm{\beta}} \ne \emptyset$. -/
def structEdge {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) : Prop :=
  α ≤ β ∧ (edgeDigit n D₁ D₂ α β).Nonempty ∧ (interSet n D₁ D₂ β).Nonempty

lemma structEdge_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    structEdge n D₁ D₂ α β =
      (α ≤ β ∧ (edgeDigit n D₁ D₂ α β).Nonempty ∧ (interSet n D₁ D₂ β).Nonempty) := by
  unfold structEdge; rfl

@[simp] lemma structEdge_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k} :
    structEdge n D₁ D₂ α β ↔
      α ≤ β ∧ (edgeDigit n D₁ D₂ α β).Nonempty ∧ (interSet n D₁ D₂ β).Nonempty := by
  unfold structEdge; rfl

/-- Strict directed path relation $\bm{\alpha} \prec \bm{\beta}$ in $\Gamma_\Sigma$. -/
def structReach {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) : Prop :=
  Relation.TransGen (fun u v : FaceCode k ↦ u ≠ v ∧ structEdge n D₁ D₂ u v) α β

lemma structReach_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    structReach n D₁ D₂ α β =
      Relation.TransGen (fun u v : FaceCode k ↦ u ≠ v ∧ structEdge n D₁ D₂ u v) α β := by
  unfold structReach; rfl

@[simp] lemma structReach_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k} :
    structReach n D₁ D₂ α β ↔
      Relation.TransGen (fun u v : FaceCode k ↦ u ≠ v ∧ structEdge n D₁ D₂ u v) α β := by
  unfold structReach; rfl

/-- Reflexive-transitive reachability $\bm{\alpha} \preccurlyeq \bm{\beta}$ in $\Gamma_\Sigma$
(when $\bm{\alpha}$ is a vertex, i.e. $F_{\bm{\alpha}} \ne \emptyset$). -/
def structReachEq {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) : Prop :=
  α = β ∨ structReach n D₁ D₂ α β

lemma structReachEq_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    structReachEq n D₁ D₂ α β = (α = β ∨ structReach n D₁ D₂ α β) := by
  unfold structReachEq; rfl

@[simp] lemma structReachEq_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k} :
    structReachEq n D₁ D₂ α β ↔ α = β ∨ structReach n D₁ D₂ α β := by
  unfold structReachEq; rfl

end

end Papers.arxiv_2410_03388
