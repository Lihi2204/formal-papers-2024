module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edison Alberto Fernández-Culma, "Extended
   derivations of algebras", arXiv:2402.06924, https://arxiv.org/abs/2402.06924, DOI:
   https://doi.org/10.1080/00927872.2024.2414393. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2402_06924.Decomposition
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# 7-Dimensional Nilpotent Lie Algebras $\mathfrak{g}_I(\alpha)$ and $\mathfrak{g}_G$: Basic Spaces

This module formalizes the first part of the final 7-dimensional nilpotent Lie algebra example
(`main.tex:570-653`) of Edison Alberto Fernández-Culma, *Extended derivations of algebras*
(`arXiv:2402.06924`), over any field $K$ of characteristic $0$ (in particular $\mathbb{C}$):

* **Definition and Lie algebra structure (`main.tex:571-585, 625-637`)**: The family
  $\mathfrak{g}_I(\alpha)$ (`gI`) and $\mathfrak{g}_G = \mathfrak{g}_I(0)$ (`gG`) on $K^7$,
  with anti-commutativity, Jacobi identity, $6$-step nilpotency, and center
  $\mathrm{Z}(\mathfrak{g}_I(\alpha)) = \mathrm{span}\{e_7\}$.
* **Quasicentroid (`main.tex:589, 640`)**: Explicit characterization and
  $\dim \mathrm{QC}(\mathfrak{g}_I(\alpha)) = 8$ for all $\alpha \in K$.
* **$(t, 1, 0)$-derivations (`main.tex:590, 641`)**: Explicit dimensions
  $\dim \mathcal{D}(0, 1, 0) = 7$, $\dim \mathcal{D}(1, 1, 0) = 3$, and
  $\dim \mathcal{D}(t, 1, 0) = 2$ for $t \neq 0, 1$.
* **Reduction of $\mathcal{T}(t)(\mathfrak{g}_I(\alpha))$ (`main.tex:591-594, 642`)**:
  Exact linear isomorphisms showing
  $\dim \mathcal{T}(t) = \dim \mathcal{D}(1 - 2t, 1, 1) + 8$ ($t \neq \pm \frac{1}{2}$),
  $\dim \mathcal{T}(-\frac{1}{2}) = \dim \mathcal{D}(2, 1, 1) + 7$, and
  $\dim \mathcal{T}(\frac{1}{2}) = 16$ for all $\alpha \in K$.
-/

public section

namespace Papers.arxiv_2402_06924

variable {K : Type*} [Field K]

section AlgebraDefinition

/-- Coordinate formula for the Lie bracket of $\mathfrak{g}_I(\alpha)$ on $K^7$
(`main.tex:573-585`), indexing the basis $e_1, \dots, e_7$ by `Fin 7` (`0..6`). -/
def gI (α : K) : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] (Fin 7 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ ![0, 0,
      x 0 * y 1 - x 1 * y 0,
      x 0 * y 2 - x 2 * y 0,
      (x 0 * y 3 - x 3 * y 0) + (x 1 * y 2 - x 2 * y 1),
      (x 0 * y 4 - x 4 * y 0) + (x 1 * y 3 - x 3 * y 1),
      (x 0 * y 5 - x 5 * y 0) + (1 - α) * (x 1 * y 4 - x 4 * y 1) +
        α * (x 2 * y 3 - x 3 * y 2)])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- The 7-dimensional nilpotent Lie algebra $\mathfrak{g}_G = \mathfrak{g}_I(0)$
(`main.tex:625-637`). -/
def gG : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] (Fin 7 → K) := gI 0

theorem gG_def : (gG : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] (Fin 7 → K)) = gI 0 := by rfl

@[simp] theorem gI_apply_0 (α : K) (x y : Fin 7 → K) : gI α x y 0 = 0 := by rfl
@[simp] theorem gI_apply_1 (α : K) (x y : Fin 7 → K) : gI α x y 1 = 0 := by rfl
@[simp] theorem gI_apply_2 (α : K) (x y : Fin 7 → K) :
    gI α x y 2 = x 0 * y 1 - x 1 * y 0 := by rfl
@[simp] theorem gI_apply_3 (α : K) (x y : Fin 7 → K) :
    gI α x y 3 = x 0 * y 2 - x 2 * y 0 := by rfl
@[simp] theorem gI_apply_4 (α : K) (x y : Fin 7 → K) :
    gI α x y 4 = (x 0 * y 3 - x 3 * y 0) + (x 1 * y 2 - x 2 * y 1) := by rfl
@[simp] theorem gI_apply_5 (α : K) (x y : Fin 7 → K) :
    gI α x y 5 = (x 0 * y 4 - x 4 * y 0) + (x 1 * y 3 - x 3 * y 1) := by rfl
@[simp] theorem gI_apply_6 (α : K) (x y : Fin 7 → K) :
    gI α x y 6 =
      (x 0 * y 5 - x 5 * y 0) + (1 - α) * (x 1 * y 4 - x 4 * y 1) +
        α * (x 2 * y 3 - x 3 * y 2) := by rfl

/-- The 9 nonzero basis brackets defining $\mathfrak{g}_I(\alpha)$ (`main.tex:577-582`). -/
theorem gI_basis_brackets (α : K) :
    gI α (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 ∧
    gI α (Pi.single 0 1) (Pi.single 2 1) = Pi.single 3 1 ∧
    gI α (Pi.single 0 1) (Pi.single 3 1) = Pi.single 4 1 ∧
    gI α (Pi.single 0 1) (Pi.single 4 1) = Pi.single 5 1 ∧
    gI α (Pi.single 0 1) (Pi.single 5 1) = Pi.single 6 1 ∧
    gI α (Pi.single 1 1) (Pi.single 2 1) = Pi.single 4 1 ∧
    gI α (Pi.single 1 1) (Pi.single 3 1) = Pi.single 5 1 ∧
    gI α (Pi.single 1 1) (Pi.single 4 1) = (1 - α) • Pi.single 6 1 ∧
    gI α (Pi.single 2 1) (Pi.single 3 1) = α • Pi.single 6 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)

@[simp] theorem gI_single_6_left (α : K) (y : Fin 7 → K) : gI α (Pi.single 6 1) y = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem gI_single_6_right (α : K) (x : Fin 7 → K) : gI α x (Pi.single 6 1) = 0 := by
  ext i; fin_cases i <;> simp

/-- $\mathfrak{g}_I(\alpha)$ is anti-commutative (`main.tex:571-585`). -/
theorem isAnticommutative_gI (α : K) : IsAnticommutative (gI α) :=
  isAnticommutative_iff.mpr fun x y ↦ by ext i; fin_cases i <;> simp <;> ring

theorem isSymmOrSkew_gI (α : K) : IsSymmOrSkew (gI α) :=
  (isAnticommutative_gI α).isSymmOrSkew

/-- The Jacobi identity holds for $\mathfrak{g}_I(\alpha)$ (`main.tex:571-585`). -/
theorem gI_jacobi (α : K) (x y z : Fin 7 → K) :
    gI α x (gI α y z) + gI α y (gI α z x) + gI α z (gI α x y) = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- $\mathfrak{g}_I(\alpha)$ is $6$-step nilpotent: every $6$-fold nested bracket vanishes
(`main.tex:571`). -/
theorem gI_nilpotent_six (α : K) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : Fin 7 → K) :
    gI α x₁ (gI α x₂ (gI α x₃ (gI α x₄ (gI α x₅ (gI α x₆ x₇))))) = 0 := by
  set v₂ := gI α x₆ x₇; set v₃ := gI α x₅ v₂; set v₄ := gI α x₄ v₃
  set v₅ := gI α x₃ v₄; set v₆ := gI α x₂ v₅
  have h2 : v₂ 0 = 0 ∧ v₂ 1 = 0 := ⟨rfl, rfl⟩
  have h3 : v₃ 0 = 0 ∧ v₃ 1 = 0 ∧ v₃ 2 = 0 := ⟨rfl, rfl, by simp [v₃, h2.1, h2.2]⟩
  have h4 : v₄ 0 = 0 ∧ v₄ 1 = 0 ∧ v₄ 2 = 0 ∧ v₄ 3 = 0 :=
    ⟨rfl, rfl, by simp [v₄, h3.1, h3.2.1], by simp [v₄, h3.1, h3.2.2]⟩
  have h5 : v₅ 0 = 0 ∧ v₅ 1 = 0 ∧ v₅ 2 = 0 ∧ v₅ 3 = 0 ∧ v₅ 4 = 0 :=
    ⟨rfl, rfl, by simp [v₅, h4.1, h4.2.1], by simp [v₅, h4.1, h4.2.2.1],
      by simp [v₅, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]⟩
  have h6 : v₆ 0 = 0 ∧ v₆ 1 = 0 ∧ v₆ 2 = 0 ∧ v₆ 3 = 0 ∧ v₆ 4 = 0 ∧ v₆ 5 = 0 :=
    ⟨rfl, rfl, by simp [v₆, h5.1, h5.2.1], by simp [v₆, h5.1, h5.2.2.1],
      by simp [v₆, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1],
      by simp [v₆, h5.1, h5.2.1, h5.2.2.2.1, h5.2.2.2.2]⟩
  ext i; fin_cases i <;> simp [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2]

/-- The center of $\mathfrak{g}_I(\alpha)$ is the 1-dimensional span of $e_7$
(`Pi.single 6 1`). -/
theorem mem_algebraCenter_gI_iff (α : K) (z : Fin 7 → K) :
    z ∈ algebraCenter (gI α) ↔ ∀ i : Fin 7, i ≠ 6 → z i = 0 := by
  rw [(isSymmOrSkew_gI α).mem_algebraCenter_iff]
  constructor
  · intro hz i hi
    have h0 := congr_fun (hz (Pi.single 0 1)); have h1 := congr_fun (hz (Pi.single 1 1))
    fin_cases i
    · simpa using h1 2
    · simpa using h0 2
    · simpa using h0 3
    · simpa using h0 4
    · simpa using h0 5
    · simpa using h0 6
    · exact (hi rfl).elim
  · intro hz y; ext i
    fin_cases i <;> simp [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
      hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]

private theorem gI_self (α : K) (x : Fin 7 → K) : gI α x x = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Canonical `LieRing` structure on `LinearMap.BilinLie (gI α)` (`main.tex:571-585`). -/
@[instance_reducible]
def gILieRing (α : K) : LieRing (LinearMap.BilinLie (gI α)) :=
  LinearMap.BilinLie.lieRing (gI_self α) (gI_jacobi α)

/-- Canonical `LieAlgebra` structure on `LinearMap.BilinLie (gI α)` (`main.tex:571-585`). -/
@[instance_reducible]
def gILieAlgebra (α : K) : @LieAlgebra K (LinearMap.BilinLie (gI α)) _ (gILieRing α) :=
  LinearMap.BilinLie.lieAlgebra (gI_self α) (gI_jacobi α)

/-- $\mathfrak{g}_I(\alpha)$ is a nilpotent Lie algebra (`LieRing.IsNilpotent`) for every
$\alpha \in K$ (`main.tex:571`). -/
theorem gI_isNilpotent (α : K) :
    @LieRing.IsNilpotent (LinearMap.BilinLie (gI α)) (gILieRing α) := by
  let : LieRing (LinearMap.BilinLie (gI α)) := gILieRing α
  let : LieAlgebra K (LinearMap.BilinLie (gI α)) := gILieAlgebra α
  have hind : ∀ k : ℕ,
      ∀ v ∈ LieModule.lowerCentralSeries K (LinearMap.BilinLie (gI α))
        (LinearMap.BilinLie (gI α)) k,
      ∀ i : Fin 7, i.val < k → v.val i = 0 := by
    intro k; induction k with
    | zero =>
      intro v _ i hi
      omega
    | succ k ih =>
      intro v hv i hi
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, _, b, hb, rfl⟩ := h
        change gI α a.val b.val i = 0
        fin_cases i <;> dsimp at hi
        · rfl
        · rfl
        · have hb0 := ih b hb 0 (by change 0 < k; omega)
          have hb1 := ih b hb 1 (by change 1 < k; omega)
          simp [hb0, hb1]
        · have hb0 := ih b hb 0 (by change 0 < k; omega)
          have hb2 := ih b hb 2 (by change 2 < k; omega)
          simp [hb0, hb2]
        · have hb0 := ih b hb 0 (by change 0 < k; omega)
          have hb1 := ih b hb 1 (by change 1 < k; omega)
          have hb2 := ih b hb 2 (by change 2 < k; omega)
          have hb3 := ih b hb 3 (by change 3 < k; omega)
          simp [hb0, hb1, hb2, hb3]
        · have hb0 := ih b hb 0 (by change 0 < k; omega)
          have hb1 := ih b hb 1 (by change 1 < k; omega)
          have hb3 := ih b hb 3 (by change 3 < k; omega)
          have hb4 := ih b hb 4 (by change 4 < k; omega)
          simp [hb0, hb1, hb3, hb4]
        · have hb0 := ih b hb 0 (by change 0 < k; omega)
          have hb1 := ih b hb 1 (by change 1 < k; omega)
          have hb2 := ih b hb 2 (by change 2 < k; omega)
          have hb3 := ih b hb 3 (by change 3 < k; omega)
          have hb4 := ih b hb 4 (by change 4 < k; omega)
          have hb5 := ih b hb 5 (by change 5 < k; omega)
          simp [hb0, hb1, hb2, hb3, hb4, hb5]
      | zero => simp
      | add u w _ _ hu hw => change u.val i + w.val i = 0; rw [hu, hw, add_zero]
      | smul c z _ hz => change c * z.val i = 0; rw [hz, mul_zero]
  refine ⟨⟨7, ?_⟩⟩
  rw [eq_bot_iff]; intro x hx
  have hx' : x ∈ LieModule.lowerCentralSeries K (LinearMap.BilinLie (gI α))
      (LinearMap.BilinLie (gI α)) 7 := by
    rwa [← SetLike.mem_coe, LieModule.coe_lowerCentralSeries_eq_int K, SetLike.mem_coe]
  cases x with | mk val =>
  congr 1; ext i; exact hind 7 ⟨val⟩ hx' i i.2

end AlgebraDefinition

section MatrixHelpers

/-- Matrix representation of an endomorphism of $K^7$ in the standard basis. -/
def endMat (D : Module.End K (Fin 7 → K)) : Matrix (Fin 7) (Fin 7) K :=
  LinearMap.toMatrix' D

theorem endMat_def (D : Module.End K (Fin 7 → K)) : endMat D = LinearMap.toMatrix' D := by rfl

@[simp]
theorem endMat_apply (D : Module.End K (Fin 7 → K)) (i j : Fin 7) :
    endMat D i j = D (Pi.single j 1) i := by simp [endMat, LinearMap.toMatrix'_apply]

theorem endMat_mulVec (D : Module.End K (Fin 7 → K)) (x : Fin 7 → K) (i : Fin 7) :
    D x i = ∑ j : Fin 7, endMat D i j * x j := by
  simpa [endMat, Matrix.mulVec, dotProduct] using
    (congr_fun (LinearMap.toMatrix'_mulVec D x) i).symm

theorem endMat_ext {D₁ D₂ : Module.End K (Fin 7 → K)}
    (h : ∀ i j : Fin 7, endMat D₁ i j = endMat D₂ i j) : D₁ = D₂ := by
  apply LinearMap.ext; intro x; ext i
  rw [endMat_mulVec D₁ x i, endMat_mulVec D₂ x i]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h i j]

/-- The endomorphism sending $x \in K^7$ to $(\sum_j f_j x_j) e_7$. -/
def rankOneCenter (f : Fin 7 → K) : Module.End K (Fin 7 → K) where
  toFun x := (∑ j : Fin 7, f j * x j) • Pi.single 6 1
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hs : (∑ j : Fin 7, f j * (c * x j)) = c * ∑ j : Fin 7, f j * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs, mul_smul]

theorem rankOneCenter_apply (f x : Fin 7 → K) (i : Fin 7) :
    rankOneCenter f x i = if i = 6 then ∑ j : Fin 7, f j * x j else 0 := by
  change ((∑ j : Fin 7, f j * x j) • Pi.single 6 (1 : K)) i = _
  by_cases hi : i = 6 <;> simp [hi]

@[simp]
theorem rankOneCenter_apply_single (f : Fin 7 → K) (j : Fin 7) :
    rankOneCenter f (Pi.single j 1) = f j • Pi.single 6 1 := by
  ext i; rw [rankOneCenter_apply]
  have hs : ∑ k : Fin 7, f k * (Pi.single j (1 : K) : Fin 7 → K) k = f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  by_cases hi : i = 6 <;> simp [hi, hs]

@[simp]
theorem rankOneCenter_add (f g : Fin 7 → K) :
    rankOneCenter (f + g) = rankOneCenter f + rankOneCenter g := by
  apply LinearMap.ext; intro x; ext i
  by_cases hi : i = 6 <;> simp [rankOneCenter_apply, hi, add_mul, Finset.sum_add_distrib]

@[simp]
theorem rankOneCenter_smul (c : K) (f : Fin 7 → K) :
    rankOneCenter (c • f) = c • rankOneCenter f := by
  apply LinearMap.ext; intro x; ext i
  by_cases hi : i = 6
  · subst hi; simp only [rankOneCenter_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      LinearMap.smul_apply, mul_assoc, ← Finset.mul_sum]
  · simp [rankOneCenter_apply, hi]

@[simp]
theorem gI_rankOneCenter_left (α : K) (f x y : Fin 7 → K) :
    gI α (rankOneCenter f x) y = 0 := by
  ext i; fin_cases i <;> simp [rankOneCenter_apply]

@[simp]
theorem gI_rankOneCenter_right (α : K) (f x y : Fin 7 → K) :
    gI α x (rankOneCenter f y) = 0 := by
  ext i; fin_cases i <;> simp [rankOneCenter_apply]

private abbrev qcMap (c : K) (f : Fin 7 → K) : Module.End K (Fin 7 → K) :=
  c • LinearMap.id + rankOneCenter f

end MatrixHelpers

variable [CharZero K]

section QuasiCentroid

/-- Explicit characterization of $\mathrm{QC}(\mathfrak{g}_I(\alpha))$ (`main.tex:589, 640`). -/
theorem mem_quasiCentroidSubmodule_gI_iff (α : K) (R : Module.End K (Fin 7 → K)) :
    R ∈ quasiCentroidSubmodule (gI α) ↔
      ∃ (c : K) (f : Fin 7 → K), R = c • LinearMap.id + rankOneCenter f := by
  rw [mem_quasiCentroidSubmodule_iff]
  constructor
  · intro hR
    let c : K := R (Pi.single 0 1) 0
    let f : Fin 7 → K := fun j ↦ if j = 6 then R (Pi.single 6 1) 6 - c else R (Pi.single j 1) 6
    refine ⟨c, f, ?_⟩
    have hdiag : ∀ a : Fin 7, gI α (R (Pi.single a 1)) (Pi.single a 1) = 0 := fun a ↦ by
      have h1 := hR (Pi.single a 1) (Pi.single a 1)
      have h2 := isAnticommutative_iff.mp (isAnticommutative_gI α)
        (R (Pi.single a 1)) (Pi.single a 1)
      ext k; have hk1 := congr_fun h1 k; have hk2 := congr_fun h2 k
      simp only [Pi.neg_apply] at hk2
      have hs : (2 : K) * gI α (R (Pi.single a 1)) (Pi.single a 1) k = 0 := by
        linear_combination hk1 + hk2
      exact (mul_eq_zero.mp hs).resolve_left two_ne_zero
    have hRe0 : R (Pi.single 0 1) = c • Pi.single 0 1 + R (Pi.single 0 1) 6 • Pi.single 6 1 := by
      ext i; fin_cases i
      · simp [c]
      · have h := congr_fun (hdiag 0) 2; simp at h; simpa using h
      · have h := congr_fun (hdiag 0) 3; simp at h; simpa using h
      · have h := congr_fun (hdiag 0) 4; simp at h; simpa using h
      · have h := congr_fun (hdiag 0) 5; simp at h; simpa using h
      · have h := congr_fun (hdiag 0) 6; simp at h; simpa using h
      · simp
    have h0j : ∀ j : Fin 7, gI α (Pi.single 0 1) (R (Pi.single j 1)) =
        c • gI α (Pi.single 0 1) (Pi.single j 1) := fun j ↦ by
      rw [← hR (Pi.single 0 1) (Pi.single j 1), hRe0]; simp
    have h11 : R (Pi.single 1 1) 0 = 0 := by simpa using congr_fun (hdiag 1) 2
    apply endMat_ext; intro i j
    simp only [endMat_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      rankOneCenter_apply_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · fin_cases j
      · simp [c]
      · simpa using h11
      · simpa [h11] using (congr_fun (hR (Pi.single 1 1) (Pi.single 2 1)) 2).symm
      · simpa [h11] using (congr_fun (hR (Pi.single 1 1) (Pi.single 3 1)) 2).symm
      · simpa [h11] using (congr_fun (hR (Pi.single 1 1) (Pi.single 4 1)) 2).symm
      · simpa [h11] using (congr_fun (hR (Pi.single 1 1) (Pi.single 5 1)) 2).symm
      · simpa [h11] using (congr_fun (hR (Pi.single 1 1) (Pi.single 6 1)) 2).symm
    · have h := congr_fun (h0j j) 2; fin_cases j <;> simpa using h
    · have h := congr_fun (h0j j) 3; fin_cases j <;> simpa using h
    · have h := congr_fun (h0j j) 4; fin_cases j <;> simpa using h
    · have h := congr_fun (h0j j) 5; fin_cases j <;> simpa using h
    · have h := congr_fun (h0j j) 6; fin_cases j <;> simpa using h
    · fin_cases j <;> simp [f]
  · rintro ⟨c, f, rfl⟩ x y; simp

/-- Explicit linear isomorphism $\mathrm{QC}(\mathfrak{g}_I(\alpha)) \simeq K \times K^7$
(`main.tex:589, 640`). -/
def quasiCentroidEquiv (α : K) :
    quasiCentroidSubmodule (gI α) ≃ₗ[K] K × (Fin 7 → K) where
  toFun R :=
    (R.1 (Pi.single 0 1) 0,
     fun j ↦ if j = 6 then R.1 (Pi.single 6 1) 6 - R.1 (Pi.single 0 1) 0
             else R.1 (Pi.single j 1) 6)
  invFun cf := ⟨qcMap cf.1 cf.2, (mem_quasiCentroidSubmodule_gI_iff α _).mpr ⟨cf.1, cf.2, rfl⟩⟩
  map_add' _ _ := Prod.ext (by simp)
    (funext fun j ↦ by by_cases hj : j = 6 <;> simp [hj]; ring)
  map_smul' _ _ := Prod.ext (by simp)
    (funext fun j ↦ by by_cases hj : j = 6 <;> simp [hj, mul_sub])
  left_inv R := by
    rcases (mem_quasiCentroidSubmodule_gI_iff α R.1).mp R.2 with ⟨c, f, hR⟩
    apply Subtype.ext
    change qcMap (R.1 (Pi.single 0 1) 0)
      (fun j ↦ if j = 6 then R.1 (Pi.single 6 1) 6 - R.1 (Pi.single 0 1) 0
               else R.1 (Pi.single j 1) 6) = R.1
    rw [hR]
    have hc : qcMap c f (Pi.single 0 1) 0 = c := by simp [qcMap]
    have hf : (fun j : Fin 7 ↦ if j = 6 then qcMap c f (Pi.single 6 1) 6 - c
        else qcMap c f (Pi.single j 1) 6) = f := by
      ext j; by_cases hj : j = 6 <;> simp [qcMap, hj]
    change qcMap (qcMap c f (Pi.single 0 1) 0) _ = qcMap c f
    rw [hc, hf]
  right_inv _ := Prod.ext (by simp [qcMap])
    (funext fun j ↦ by by_cases hj : j = 6 <;> simp [qcMap, hj])

/-- For every $\alpha \in K$ (including $\alpha = 0$),
$\dim \mathrm{QC}(\mathfrak{g}_I(\alpha)) = 8$ (`main.tex:589, 640`). -/
theorem finrank_quasiCentroid_gI (α : K) :
    Module.finrank K (quasiCentroidSubmodule (gI α)) = 8 := by
  rw [(quasiCentroidEquiv α).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun]

end QuasiCentroid

section AlphaBetaGammaOneZero

/-- Characterization of $\mathcal{D}(t, 1, 0)(\mathfrak{g}_I(\alpha))$ (`main.tex:590, 641`). -/
theorem mem_D_t_one_zero_gI_iff (α t : K) (M : Module.End K (Fin 7 → K)) :
    M ∈ alphaBetaGammaDerivationSubmodule (gI α) t 1 0 ↔
      ∃ (c : K) (f : Fin 7 → K),
        M = c • LinearMap.id + rankOneCenter f ∧
        (t - 1) * c = 0 ∧
        (∀ i : Fin 7, 2 ≤ i.1 → t * f i = 0) := by
  constructor
  · intro hM
    rcases (mem_quasiCentroidSubmodule_gI_iff α M).mp
      ((isSymmOrSkew_gI α).alphaBetaGamma_one_zero_le_quasiCentroid t hM) with ⟨c, f, rfl⟩
    have hb := gI_basis_brackets α
    have h01 := mem_alphaBetaGammaDerivationSubmodule_iff.mp hM (Pi.single 0 1) (Pi.single 1 1)
    rw [hb.1] at h01
    have htc : t * c = c := by simpa using congr_fun h01 2
    refine ⟨c, f, rfl, by linear_combination htc, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · simpa using congr_fun h01 6
    · have h := mem_alphaBetaGammaDerivationSubmodule_iff.mp hM (Pi.single 0 1) (Pi.single 2 1)
      rw [hb.2.1] at h; simpa using congr_fun h 6
    · have h := mem_alphaBetaGammaDerivationSubmodule_iff.mp hM (Pi.single 0 1) (Pi.single 3 1)
      rw [hb.2.2.1] at h; simpa using congr_fun h 6
    · have h := mem_alphaBetaGammaDerivationSubmodule_iff.mp hM (Pi.single 0 1) (Pi.single 4 1)
      rw [hb.2.2.2.1] at h; simpa using congr_fun h 6
    · have h := mem_alphaBetaGammaDerivationSubmodule_iff.mp hM (Pi.single 0 1) (Pi.single 5 1)
      rw [hb.2.2.2.2.1] at h
      have h' : t * (c + f 6) = c := by simpa using congr_fun h 6
      have hf6 : t * f 6 = 0 := by linear_combination h' - htc
      exact hf6
  · rintro ⟨c, f, rfl, hc, hf⟩
    rw [mem_alphaBetaGammaDerivationSubmodule_iff]
    intro x y
    have htc : t * c = c := by linear_combination hc
    ext i; fin_cases i
    · simp [rankOneCenter_apply]
    · simp [rankOneCenter_apply]
    · simp [rankOneCenter_apply, ← mul_assoc, htc]
    · simp [rankOneCenter_apply, ← mul_assoc, htc]
    · simp [rankOneCenter_apply, ← mul_assoc, htc]
    · simp [rankOneCenter_apply, ← mul_assoc, htc]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        rankOneCenter_apply, map_add, map_smul, gI_rankOneCenter_left, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, one_smul, zero_smul, add_zero]
      have hsum : t * ∑ j : Fin 7, f j * gI α x y j = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        fin_cases j
        · simp
        · simp
        · rw [← mul_assoc]; have h := hf ⟨2, by decide⟩ (by decide)
          dsimp only at h ⊢; rw [h, zero_mul]
        · rw [← mul_assoc]; have h := hf ⟨3, by decide⟩ (by decide)
          dsimp only at h ⊢; rw [h, zero_mul]
        · rw [← mul_assoc]; have h := hf ⟨4, by decide⟩ (by decide)
          dsimp only at h ⊢; rw [h, zero_mul]
        · rw [← mul_assoc]; have h := hf ⟨5, by decide⟩ (by decide)
          dsimp only at h ⊢; rw [h, zero_mul]
        · rw [← mul_assoc]; have h := hf ⟨6, by decide⟩ (by decide)
          dsimp only at h ⊢; rw [h, zero_mul]
      change t * (c * gI α x y 6 + ∑ j : Fin 7, f j * gI α x y j) = c * gI α x y 6 + 0
      linear_combination hsum + htc * gI α x y 6

/-- $\dim \mathcal{D}(0, 1, 0)(\mathfrak{g}_I(\alpha)) = 7$ (`main.tex:590, 641`). -/
theorem finrank_D_zero_one_zero_gI (α : K) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 0 1 0) = 7 := by
  let e : alphaBetaGammaDerivationSubmodule (gI α) 0 1 0 ≃ₗ[K] (Fin 7 → K) :=
    { toFun := fun M j ↦ M.1 (Pi.single j 1) 6
      invFun := fun f ↦ ⟨rankOneCenter f,
        (mem_D_t_one_zero_gI_iff α 0 _).mpr ⟨0, f, by simp, by ring, fun _ _ ↦ by simp⟩⟩
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp
      left_inv := fun M ↦ by
        rcases (mem_D_t_one_zero_gI_iff α 0 M.1).mp M.2 with ⟨c, f, hM, hc, _⟩
        have hc0 : c = 0 := by linear_combination -hc
        subst hc0; apply Subtype.ext
        change rankOneCenter (fun j ↦ M.1 (Pi.single j 1) 6) = M.1
        rw [hM, zero_smul, zero_add]; congr 1; ext j; simp
      right_inv := fun _ ↦ by ext j; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- $\dim \mathcal{D}(1, 1, 0)(\mathfrak{g}_I(\alpha)) = 3$ (`main.tex:590, 641`). -/
theorem finrank_D_one_one_zero_gI (α : K) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 1 1 0) = 3 := by
  let e : alphaBetaGammaDerivationSubmodule (gI α) 1 1 0 ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun M ↦ ![M.1 (Pi.single 0 1) 0, M.1 (Pi.single 0 1) 6, M.1 (Pi.single 1 1) 6]
      invFun := fun v ↦ ⟨qcMap (v 0) ![v 1, v 2, 0, 0, 0, 0, 0],
        (mem_D_t_one_zero_gI_iff α 1 _).mpr ⟨v 0, ![v 1, v 2, 0, 0, 0, 0, 0], rfl, by ring,
          fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun M ↦ by
        rcases (mem_D_t_one_zero_gI_iff α 1 M.1).mp M.2 with ⟨c, f, hM, _, hf⟩
        apply Subtype.ext
        change qcMap (M.1 (Pi.single 0 1) 0)
          ![M.1 (Pi.single 0 1) 6, M.1 (Pi.single 1 1) 6, 0, 0, 0, 0, 0] = M.1
        rw [hM]
        have hc' : qcMap c f (Pi.single 0 1) 0 = c := by simp [qcMap]
        have hf' : ![qcMap c f (Pi.single 0 1) 6, qcMap c f (Pi.single 1 1) 6,
            0, 0, 0, 0, 0] = f := by
          ext j; fin_cases j
          · simp [qcMap]
          · simp [qcMap]
          · simpa using (hf 2 (by decide)).symm
          · simpa using (hf 3 (by decide)).symm
          · simpa using (hf 4 (by decide)).symm
          · simpa using (hf 5 (by decide)).symm
          · simpa using (hf 6 (by decide)).symm
        change qcMap (qcMap c f (Pi.single 0 1) 0) _ = qcMap c f
        rw [hc', hf']
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp [qcMap] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- $\dim \mathcal{D}(t, 1, 0)(\mathfrak{g}_I(\alpha)) = 2$ for $t \neq 0, 1$
(`main.tex:590, 641`). -/
theorem finrank_D_t_one_zero_gI (α t : K) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) t 1 0) = 2 := by
  let e : alphaBetaGammaDerivationSubmodule (gI α) t 1 0 ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun M ↦ ![M.1 (Pi.single 0 1) 6, M.1 (Pi.single 1 1) 6]
      invFun := fun v ↦ ⟨rankOneCenter ![v 0, v 1, 0, 0, 0, 0, 0],
        (mem_D_t_one_zero_gI_iff α t _).mpr ⟨0, ![v 0, v 1, 0, 0, 0, 0, 0], by simp, by ring,
          fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun M ↦ by
        rcases (mem_D_t_one_zero_gI_iff α t M.1).mp M.2 with ⟨c, f, hM, hc, hf⟩
        have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr ht1)
        subst hc0; apply Subtype.ext
        change rankOneCenter ![M.1 (Pi.single 0 1) 6, M.1 (Pi.single 1 1) 6, 0, 0, 0, 0, 0] = M.1
        rw [hM, zero_smul, zero_add]; congr 1; ext j
        fin_cases j
        · simp
        · simp
        · exact ((mul_eq_zero.mp (hf 2 (by decide))).resolve_left ht0).symm
        · exact ((mul_eq_zero.mp (hf 3 (by decide))).resolve_left ht0).symm
        · exact ((mul_eq_zero.mp (hf 4 (by decide))).resolve_left ht0).symm
        · exact ((mul_eq_zero.mp (hf 5 (by decide))).resolve_left ht0).symm
        · exact ((mul_eq_zero.mp (hf 6 (by decide))).resolve_left ht0).symm
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end AlphaBetaGammaOneZero

section TDerivationReduction

private def tPairSubmodule (α t : K) :
    Submodule K (Module.End K (Fin 7 → K) × (K × (Fin 7 → K))) where
  carrier := {X | ∀ x y,
    ((1 - 2 * t) • X.1 - qcMap X.2.1 X.2.2) (gI α x y) = gI α (X.1 x) y + gI α x (X.1 y)}
  add_mem' {X Y} hX hY x y := by
    ext i; have hx := congr_fun (hX x y) i; have hy := congr_fun (hY x y) i
    simp only [qcMap, Prod.fst_add, Prod.snd_add, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, rankOneCenter_add, map_add, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx hy ⊢
    linear_combination hx + hy
  zero_mem' x y := by ext i; simp [qcMap, rankOneCenter_apply]
  smul_mem' a {X} hX x y := by
    ext i; have hx := congr_fun (hX x y) i
    simp only [qcMap, Prod.smul_fst, Prod.smul_snd, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, rankOneCenter_smul, map_smul, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linear_combination a * hx

private theorem tDerivation_P_eq {α t : K}
    {T : Module.End K (Fin 7 → K) × Module.End K (Fin 7 → K) × Module.End K (Fin 7 → K)}
    (hT : T ∈ tDerivationSubmodule (gI α) t) :
    T.1 = (1 - 2 * t) • ((2⁻¹ : K) • (T.2.1 + T.2.2)) - (2⁻¹ : K) • (T.2.1 - T.2.2) := by
  have h0 := (mem_tDerivationSubmodule_iff.mp hT).1
  apply LinearMap.ext; intro x; ext i
  have hx := congr_fun (LinearMap.congr_fun h0 x) i
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
  field_simp [two_ne_zero]; linear_combination 2 * hx

private def tDerivationEquivTPair (α t : K) :
    tDerivationSubmodule (gI α) t ≃ₗ[K] tPairSubmodule α t where
  toFun T :=
    let Q := (2⁻¹ : K) • (T.1.2.1 + T.1.2.2)
    let R := (2⁻¹ : K) • (T.1.2.1 - T.1.2.2)
    let hR := (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
      (mem_tDerivationSubmodule_iff.mp T.2).2
    let cf := quasiCentroidEquiv α ⟨R, hR⟩
    ⟨(Q, cf), fun x y ↦ by
      have hPQ := mem_nearlyDerivationSubmodule_iff.mp
        ((isSymmOrSkew_gI α).average_mem_nearlyDerivationSubmodule
          (mem_tDerivationSubmodule_iff.mp T.2).2) x y
      have hReq : qcMap cf.1 cf.2 = R :=
        congr_arg Subtype.val ((quasiCentroidEquiv α).left_inv ⟨R, hR⟩)
      dsimp only at hPQ ⊢; rwa [hReq, ← tDerivation_P_eq T.2]⟩
  invFun X :=
    let R := qcMap X.1.2.1 X.1.2.2; let Q := X.1.1
    ⟨((1 - 2 * t) • Q - R, Q + R, Q - R), mem_tDerivationSubmodule_iff.mpr ⟨by
      apply LinearMap.ext; intro x; ext i
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
        smul_eq_mul]
      ring, fun x y ↦ by
      have hRxy := mem_quasiCentroidSubmodule_iff.mp
        ((mem_quasiCentroidSubmodule_gI_iff α R).mpr ⟨X.1.2.1, X.1.2.2, rfl⟩) x y
      have hX := X.2 x y
      simp only [LinearMap.sub_apply] at hX
      simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
      rw [hX, hRxy]; abel⟩⟩
  map_add' S T := Subtype.ext <| Prod.ext
    (by apply LinearMap.ext; intro x; ext i; simp; ring) <| by
      have hsum : (⟨(2⁻¹ : K) • ((S + T).1.2.1 - (S + T).1.2.2),
            (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
              (mem_tDerivationSubmodule_iff.mp (S + T).2).2⟩ : quasiCentroidSubmodule (gI α)) =
          ⟨(2⁻¹ : K) • (S.1.2.1 - S.1.2.2), (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
            (mem_tDerivationSubmodule_iff.mp S.2).2⟩ +
          ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2), (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
            (mem_tDerivationSubmodule_iff.mp T.2).2⟩ := by
        apply Subtype.ext; apply LinearMap.ext; intro x; ext i; simp; ring
      change quasiCentroidEquiv α _ = quasiCentroidEquiv α _ + quasiCentroidEquiv α _
      rw [← map_add]; exact congr_arg (quasiCentroidEquiv α) hsum
  map_smul' a T := Subtype.ext <| Prod.ext
    (by apply LinearMap.ext; intro x; ext i; simp; ring) <| by
      have hsmul : (⟨(2⁻¹ : K) • ((a • T).1.2.1 - (a • T).1.2.2),
            (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
              (mem_tDerivationSubmodule_iff.mp (a • T).2).2⟩ : quasiCentroidSubmodule (gI α)) =
          a • ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2),
            (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
              (mem_tDerivationSubmodule_iff.mp T.2).2⟩ := by
        apply Subtype.ext; apply LinearMap.ext; intro x; ext i; simp; ring
      change quasiCentroidEquiv α _ = a • quasiCentroidEquiv α _
      rw [← map_smul]; exact congr_arg (quasiCentroidEquiv α) hsmul
  left_inv T := by
    have hR := (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule
      (mem_tDerivationSubmodule_iff.mp T.2).2
    have hReq : qcMap (quasiCentroidEquiv α ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2), hR⟩).1
        (quasiCentroidEquiv α ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2), hR⟩).2 =
        (2⁻¹ : K) • (T.1.2.1 - T.1.2.2) :=
      congr_arg Subtype.val ((quasiCentroidEquiv α).left_inv ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2), hR⟩)
    have hinv : (2⁻¹ : K) * 2 = 1 := inv_mul_cancel₀ two_ne_zero
    apply Subtype.ext
    dsimp only
    refine Prod.ext (by rw [hReq, ← tDerivation_P_eq T.2]) (Prod.ext ?_ ?_)
    · rw [hReq]; apply LinearMap.ext; intro x; ext i
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination T.1.2.1 x i * hinv
    · rw [hReq]; apply LinearMap.ext; intro x; ext i
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination T.1.2.2 x i * hinv
  right_inv X := by
    have hinv : (2⁻¹ : K) * 2 = 1 := inv_mul_cancel₀ two_ne_zero
    set R := qcMap X.1.2.1 X.1.2.2; set Q := X.1.1
    apply Subtype.ext; apply Prod.ext
    · apply LinearMap.ext; intro x; ext i
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Pi.smul_apply,
        Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination Q x i * hinv
    · have hReq : (2⁻¹ : K) • ((Q + R) - (Q - R)) = R := by
        apply LinearMap.ext; intro x; ext i
        simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Pi.smul_apply,
          Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination R x i * hinv
      have hderiv : ∀ x y : Fin 7 → K,
          ((1 - 2 * t) • Q - R) (gI α x y) = gI α ((Q + R) x) y + gI α x ((Q - R) y) :=
        fun x y ↦ by
          have hRxy := mem_quasiCentroidSubmodule_iff.mp
            ((mem_quasiCentroidSubmodule_gI_iff α R).mpr ⟨X.1.2.1, X.1.2.2, rfl⟩) x y
          have hX := X.2 x y
          simp only [LinearMap.sub_apply] at hX
          simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
          rw [hX, hRxy]; abel
      have hsub : (⟨(2⁻¹ : K) • ((Q + R) - (Q - R)),
          (isSymmOrSkew_gI α).half_sub_mem_quasiCentroidSubmodule hderiv⟩ :
          quasiCentroidSubmodule (gI α)) = (quasiCentroidEquiv α).symm X.1.2 := Subtype.ext hReq
      change (quasiCentroidEquiv α) ⟨(2⁻¹ : K) • ((Q + R) - (Q - R)), _⟩ = X.1.2
      rw [hsub, (quasiCentroidEquiv α).apply_symm_apply]

/-- **Case 1 (`t ≠ 1/2` and `t ≠ -1/2`)**: Explicit linear isomorphism
$\mathcal{T}(t)(\mathfrak{g}_I(\alpha)) \simeq
\mathcal{D}(1 - 2t, 1, 1)(\mathfrak{g}_I(\alpha)) \times (K \times K^7)$ (`main.tex:591-594, 642`).
-/
def tDerivationEquivDProdQC (α t : K) (h1 : t ≠ (2 : K)⁻¹) (h2 : t ≠ -(2 : K)⁻¹) :
    tDerivationSubmodule (gI α) t ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule (gI α) (1 - 2 * t) 1 1 × (K × (Fin 7 → K)) := by
  let s : K := 1 - 2 * t
  have hs0 : s ≠ 0 := fun h ↦ h1 (by field_simp [two_ne_zero]; linear_combination -h)
  have hs2 : s - 2 ≠ 0 := fun h ↦ h2 (by field_simp [two_ne_zero]; linear_combination -h)
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  refine (tDerivationEquivTPair α t).trans
    { toFun := fun X ↦
        (⟨X.1.1 - (X.1.2.1 / (s - 2)) • LinearMap.id - s⁻¹ • rankOneCenter X.1.2.2,
          mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
            have hc : s * (X.1.2.1 / (s - 2)) - X.1.2.1 = 2 * (X.1.2.1 / (s - 2)) := by
              field_simp [hs2]; ring
            ext i; have hX := congr_fun (X.2 x y) i
            simp only [qcMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              LinearMap.add_apply, map_sub, map_smul, gI_rankOneCenter_left, gI_rankOneCenter_right,
              Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, one_smul]
              at hX ⊢
            linear_combination hX - gI α x y i * hc - rankOneCenter X.1.2.2 (gI α x y) i * hss⟩,
          X.1.2)
      invFun := fun Y ↦
        ⟨(Y.1.1 + (Y.2.1 / (s - 2)) • LinearMap.id + s⁻¹ • rankOneCenter Y.2.2, Y.2), fun x y ↦ by
          have hc : s * (Y.2.1 / (s - 2)) - Y.2.1 = 2 * (Y.2.1 / (s - 2)) := by
            field_simp [hs2]; ring
          ext i; have hD := congr_fun (mem_alphaBetaGammaDerivationSubmodule_iff.mp Y.1.2 x y) i
          simp only [qcMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.id_apply, map_add, map_smul, gI_rankOneCenter_left, gI_rankOneCenter_right,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, one_smul]
            at hD ⊢
          linear_combination hD + gI α x y i * hc + rankOneCenter Y.2.2 (gI α x y) i * hss⟩
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext <| by
        apply LinearMap.ext; intro x; ext i; simp [rankOneCenter_add]; ring) rfl
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext <| by
        apply LinearMap.ext; intro x; ext i; simp [rankOneCenter_smul]; ring) rfl
      left_inv := fun _ ↦ Subtype.ext <| Prod.ext
        (by apply LinearMap.ext; intro x; ext i; simp; ring) rfl
      right_inv := fun _ ↦ Prod.ext (Subtype.ext <| by
        apply LinearMap.ext; intro x; ext i; simp; ring) rfl }

/-- For $t \neq \pm \frac{1}{2}$ and every $\alpha \in K$,
$\dim \mathcal{T}(t)(\mathfrak{g}_I(\alpha)) =
\dim \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{g}_I(\alpha)) + 8$ (`main.tex:591-594, 642`). -/
theorem finrank_tDerivation_eq_add_eight (α t : K) (h1 : t ≠ (2 : K)⁻¹) (h2 : t ≠ -(2 : K)⁻¹) :
    Module.finrank K (tDerivationSubmodule (gI α) t) =
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) (1 - 2 * t) 1 1) + 8 := by
  rw [(tDerivationEquivDProdQC α t h1 h2).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fin_fun]

omit [CharZero K] in
private theorem neg_half_scalar_eq_zero (α : K) (Q : Module.End K (Fin 7 → K)) (c : K)
    (f : Fin 7 → K)
    (h : ∀ x y : Fin 7 → K,
      ((2 : K) • Q - qcMap c f) (gI α x y) = gI α (Q x) y + gI α x (Q y)) : c = 0 := by
  let q : Fin 7 → K := fun i ↦ Q (Pi.single i 1) i
  have hb := gI_basis_brackets α
  have h1 : 2 * q 2 - c = q 0 + q 1 := by
    have h' := h (Pi.single 0 1) (Pi.single 1 1); rw [hb.1] at h'
    simpa [q, qcMap] using congr_fun h' 2
  have h2 : 2 * q 3 - c = q 0 + q 2 := by
    have h' := h (Pi.single 0 1) (Pi.single 2 1); rw [hb.2.1] at h'
    simpa [q, qcMap] using congr_fun h' 3
  have h3 : 2 * q 4 - c = q 0 + q 3 := by
    have h' := h (Pi.single 0 1) (Pi.single 3 1); rw [hb.2.2.1] at h'
    simpa [q, qcMap] using congr_fun h' 4
  have h4 : 2 * q 5 - c = q 0 + q 4 := by
    have h' := h (Pi.single 0 1) (Pi.single 4 1); rw [hb.2.2.2.1] at h'
    simpa [q, qcMap] using congr_fun h' 5
  have h5 : 2 * q 4 - c = q 1 + q 2 := by
    have h' := h (Pi.single 1 1) (Pi.single 2 1); rw [hb.2.2.2.2.2.1] at h'
    simpa [q, qcMap] using congr_fun h' 4
  have h6 : 2 * q 5 - c = q 1 + q 3 := by
    have h' := h (Pi.single 1 1) (Pi.single 3 1); rw [hb.2.2.2.2.2.2.1] at h'
    simpa [q, qcMap] using congr_fun h' 5
  linear_combination h1 - 7 * h2 - 4 * h3 + 10 * h4 + 9 * h5 - 10 * h6

/-- **Case 2 (`t = -1/2`)**: Explicit linear isomorphism
$\mathcal{T}(-\frac{1}{2})(\mathfrak{g}_I(\alpha)) \simeq
\mathcal{D}(2, 1, 1)(\mathfrak{g}_I(\alpha)) \times K^7$ (`main.tex:593-594, 642`). -/
def tDerivationNegHalfEquiv (α : K) :
    tDerivationSubmodule (gI α) (-(2 : K)⁻¹) ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule (gI α) 2 1 1 × (Fin 7 → K) := by
  have hs : (1 - 2 * (-(2 : K)⁻¹) : K) = 2 := by field_simp [two_ne_zero]; ring
  have hinv : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  refine (tDerivationEquivTPair α (-(2 : K)⁻¹)).trans
    { toFun := fun X ↦
        (⟨X.1.1 - (2⁻¹ : K) • rankOneCenter X.1.2.2,
          mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
            have hX2 : ∀ u v, ((2 : K) • X.1.1 - qcMap X.1.2.1 X.1.2.2) (gI α u v) =
                gI α (X.1.1 u) v + gI α u (X.1.1 v) := fun u v ↦ by
              have h' := X.2 u v; rwa [hs] at h'
            have hc0 : X.1.2.1 = 0 := neg_half_scalar_eq_zero α X.1.1 X.1.2.1 X.1.2.2 hX2
            ext i; have hxy := congr_fun (hX2 x y) i
            simp only [qcMap, hc0, zero_smul, zero_add, LinearMap.sub_apply, LinearMap.smul_apply,
              map_sub, map_smul, gI_rankOneCenter_left, gI_rankOneCenter_right, Pi.sub_apply,
              Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, one_smul] at hxy ⊢
            linear_combination hxy - rankOneCenter X.1.2.2 (gI α x y) i * hinv⟩, X.1.2.2)
      invFun := fun Y ↦
        ⟨(Y.1.1 + (2⁻¹ : K) • rankOneCenter Y.2, (0, Y.2)), fun x y ↦ by
          rw [hs]; ext i
          have hD := congr_fun (mem_alphaBetaGammaDerivationSubmodule_iff.mp Y.1.2 x y) i
          simp only [qcMap, zero_smul, zero_add, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.add_apply, map_add, map_smul, gI_rankOneCenter_left, gI_rankOneCenter_right,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, one_smul]
            at hD ⊢
          linear_combination hD + rankOneCenter Y.2 (gI α x y) i * hinv⟩
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext <| by
        apply LinearMap.ext; intro x; ext i; simp [rankOneCenter_add]; ring) rfl
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext <| by
        apply LinearMap.ext; intro x; ext i; simp [rankOneCenter_smul]; ring) rfl
      left_inv := fun X ↦ Subtype.ext <| Prod.ext
        (by apply LinearMap.ext; intro x; ext i; simp)
        (Prod.ext (neg_half_scalar_eq_zero α X.1.1 X.1.2.1 X.1.2.2
          (fun u v ↦ by have h' := X.2 u v; rwa [hs] at h')).symm rfl)
      right_inv := fun _ ↦
        Prod.ext (Subtype.ext <| by apply LinearMap.ext; intro x; ext i; simp) rfl }

/-- For every $\alpha \in K$,
$\dim \mathcal{T}(-\frac{1}{2})(\mathfrak{g}_I(\alpha)) =
\dim \mathcal{D}(2, 1, 1)(\mathfrak{g}_I(\alpha)) + 7$ (`main.tex:593-594, 642`). -/
theorem finrank_tDerivation_neg_half (α : K) :
    Module.finrank K (tDerivationSubmodule (gI α) (-(2 : K)⁻¹)) =
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 2 1 1) + 7 := by
  rw [(tDerivationNegHalfEquiv α).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

private def halfQ (α : K) (v : Fin 16 → K) : Module.End K (Fin 7 → K) where
  toFun x := ![
    -(2⁻¹ : K) * v 0 * x 0, -(2⁻¹ : K) * v 0 * x 1, v 3 * x 0 - (2⁻¹ : K) * v 0 * x 2,
    v 4 * x 0 + v 3 * x 1 - (2⁻¹ : K) * v 0 * x 3, v 5 * x 0 + v 4 * x 1 - (2⁻¹ : K) * v 0 * x 4,
    v 6 * x 0 + v 7 * x 1 + v 8 * x 2 - 2 * α * v 3 * x 3 - (2⁻¹ : K) * v 0 * x 5,
    v 9 * x 0 + v 10 * x 1 + v 11 * x 2 + v 12 * x 3 + v 13 * x 4 + v 14 * x 5 + v 15 * x 6]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private def halfF (α : K) (v : Fin 16 → K) : Fin 7 → K :=
  ![v 1, v 2, (1 - α) * v 5 - v 7, α * v 4 - v 8, α * v 3, 0, 0]

private theorem halfQ_mem (α : K) (v : Fin 16 → K) (x y : Fin 7 → K) :
    (-qcMap (v 0) (halfF α v)) (gI α x y) = gI α (halfQ α v x) y + gI α x (halfQ α v y) := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  ext i; fin_cases i
  · simp [qcMap, halfQ, rankOneCenter_apply]
  · simp [qcMap, halfQ, rankOneCenter_apply]
  · simp [qcMap, halfQ, rankOneCenter_apply]; field_simp [h20]; ring
  · simp [qcMap, halfQ, rankOneCenter_apply]; field_simp [h20]; ring
  · simp [qcMap, halfQ, rankOneCenter_apply]; field_simp [h20]; ring
  · simp [qcMap, halfQ, rankOneCenter_apply]; field_simp [h20]; ring
  · simp [qcMap, halfQ, halfF, rankOneCenter_apply, Fin.sum_univ_seven]; field_simp [h20]; ring

private theorem half_characterization (α : K) (Q : Module.End K (Fin 7 → K)) (c : K)
    (f : Fin 7 → K)
    (h : ∀ x y : Fin 7 → K, (-qcMap c f) (gI α x y) = gI α (Q x) y + gI α x (Q y)) :
    let v : Fin 16 → K :=
      ![c, f 0, f 1, Q (Pi.single 0 1) 2, Q (Pi.single 0 1) 3, Q (Pi.single 0 1) 4,
        Q (Pi.single 0 1) 5, Q (Pi.single 1 1) 5, Q (Pi.single 2 1) 5,
        Q (Pi.single 0 1) 6, Q (Pi.single 1 1) 6, Q (Pi.single 2 1) 6,
        Q (Pi.single 3 1) 6, Q (Pi.single 4 1) 6, Q (Pi.single 5 1) 6, Q (Pi.single 6 1) 6]
    Q = halfQ α v ∧ f = halfF α v := by
  intro v
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hinv : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h20
  let q : Fin 7 → Fin 7 → K := fun i j ↦ Q (Pi.single j 1) i
  have eq_at : ∀ a b k : Fin 7,
      gI α (Q (Pi.single a 1)) (Pi.single b 1) k + gI α (Pi.single a 1) (Q (Pi.single b 1)) k =
      -(c * gI α (Pi.single a 1) (Pi.single b 1) k +
        if k = 6 then ∑ j : Fin 7, f j * gI α (Pi.single a 1) (Pi.single b 1) j else 0) :=
    fun a b k ↦ by
      have hk := congr_fun (h (Pi.single a 1) (Pi.single b 1)) k
      simpa only [qcMap, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, rankOneCenter_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using hk.symm
  have hq01 : q 0 1 = 0 := by simpa [q] using eq_at 1 2 3
  have hq0j : ∀ j : Fin 7, 2 ≤ j.1 → q 0 j = 0 := fun j hj ↦ by
    have h' := eq_at 1 j 2; fin_cases j <;> simp at hj <;> simpa [q] using h'
  have hq1j : ∀ j : Fin 7, 2 ≤ j.1 → q 1 j = 0 := fun j hj ↦ by
    have h' := eq_at 0 j 2; fin_cases j <;> simp at hj <;> simpa [q] using h'
  have hq21 : q 2 1 = 0 := by simpa [q, hq01] using eq_at 0 1 3
  have hq2j : ∀ j : Fin 7, 3 ≤ j.1 → q 2 j = 0 := fun j hj ↦ by
    have h' := eq_at 0 j 3; fin_cases j <;> simp at hj <;> simpa [q] using h'
  have hq31 : q 3 1 = q 2 0 := by
    have h' : -q 2 0 + q 3 1 = 0 := by simpa [q] using eq_at 0 1 4
    linear_combination h'
  have hq32 : q 3 2 = 0 := by simpa [q] using eq_at 1 2 5
  have hq10 : q 1 0 = 0 := by simpa [q, hq32] using eq_at 0 2 4
  have hq3j : ∀ j : Fin 7, 4 ≤ j.1 → q 3 j = 0 := fun j hj ↦ by
    have h' := eq_at 0 j 4; fin_cases j <;> simp at hj <;> simpa [q] using h'
  have hq41 : q 4 1 = q 3 0 := by
    have h' : -q 3 0 + q 4 1 = 0 := by simpa [q] using eq_at 0 1 5
    linear_combination h'
  have hq42 : q 4 2 = 0 := by simpa [q] using eq_at 0 2 5
  have hq43 : q 4 3 = 0 := by simpa [q, hq10] using eq_at 0 3 5
  have hq45 : q 4 5 = 0 := by simpa [q] using eq_at 0 5 5
  have hq46 : q 4 6 = 0 := by simpa [q] using eq_at 0 6 5
  have hq56 : q 5 6 = 0 := by simpa [q] using eq_at 0 6 6
  have hd01 : q 0 0 + q 1 1 = -c := by simpa [q] using eq_at 0 1 2
  have hd02 : q 0 0 + q 2 2 = -c := by simpa [q] using eq_at 0 2 3
  have hd12 : q 1 1 + q 2 2 = -c := by simpa [q] using eq_at 1 2 4
  have hd03 : q 0 0 + q 3 3 = -c := by simpa [q] using eq_at 0 3 4
  have hd04 : q 0 0 + q 4 4 = -c := by simpa [q] using eq_at 0 4 5
  have hq00 : q 0 0 = -(2⁻¹ : K) * c := by field_simp [h20]; linear_combination hd01 + hd02 - hd12
  have hq11 : q 1 1 = -(2⁻¹ : K) * c := by field_simp [h20]; linear_combination hd01 - hd02 + hd12
  have hq22 : q 2 2 = -(2⁻¹ : K) * c := by field_simp [h20]; linear_combination -hd01 + hd02 + hd12
  have hq33 : q 3 3 = -(2⁻¹ : K) * c := by linear_combination hd03 - hq00 + c * hinv
  have hq44 : q 4 4 = -(2⁻¹ : K) * c := by linear_combination hd04 - hq00 + c * hinv
  have hf2 : f 2 = (1 - α) * q 4 0 - q 5 1 := by
    have h' : -((1 - α) * q 4 0) + q 5 1 = -f 2 := by
      simpa [q, Fin.sum_univ_seven] using eq_at 0 1 6
    linear_combination h'
  have hf3 : f 3 = α * q 3 0 - q 5 2 := by
    have h' : -(α * q 3 0) + q 5 2 = -f 3 := by simpa [q, Fin.sum_univ_seven] using eq_at 0 2 6
    linear_combination h'
  have hf4 : f 4 = α * q 2 0 := by
    have h' : -(α * q 3 1) + (1 - α) * q 4 2 = -f 4 := by
      simpa [q, Fin.sum_univ_seven] using eq_at 1 2 6
    linear_combination h' + α * hq31 - (1 - α) * hq42
  have hq53 : q 5 3 = -2 * α * q 2 0 := by
    have h' : α * q 2 0 + q 5 3 = -f 4 := by simpa [q, Fin.sum_univ_seven] using eq_at 0 3 6
    linear_combination h' - hf4
  have hf5 : f 5 = 0 := by
    have h' : α * q 2 1 + (1 - α) * q 4 3 = -f 5 := by
      simpa [q, Fin.sum_univ_seven] using eq_at 1 3 6
    linear_combination h' - α * hq21 - (1 - α) * hq43
  have hq54 : q 5 4 = 0 := by
    have h' : (1 - α) * q 1 0 + q 5 4 = -f 5 := by simpa [q, Fin.sum_univ_seven] using eq_at 0 4 6
    linear_combination h' - (1 - α) * hq10 - hf5
  have hf6_a : (1 - α) * f 6 = 0 := by
    have h' : (1 - α) * q 1 1 + (1 - α) * q 4 4 = -(c * (1 - α) + f 6 * (1 - α)) := by
      simpa [q, Fin.sum_univ_seven] using eq_at 1 4 6
    linear_combination h' - (1 - α) * hq11 - (1 - α) * hq44 + (1 - α) * c * hinv
  have hf6_b : α * f 6 = 0 := by
    have h' : α * q 2 2 + α * q 3 3 = -(c * α + f 6 * α) := by
      simpa [q, Fin.sum_univ_seven] using eq_at 2 3 6
    linear_combination h' - α * hq22 - α * hq33 + α * c * hinv
  have hf6 : f 6 = 0 := by linear_combination hf6_a + hf6_b
  have hq55 : q 5 5 = -(2⁻¹ : K) * c := by
    have h' : q 0 0 + q 5 5 = -(c + f 6) := by simpa [q, Fin.sum_univ_seven] using eq_at 0 5 6
    linear_combination h' - hq00 - hf6 + c * hinv
  refine ⟨endMat_ext fun i j ↦ ?_, by
    ext i; fin_cases i <;> simp [halfF, v, q, hf2, hf3, hf4, hf5, hf6]⟩
  fin_cases i
  · fin_cases j <;> simp [endMat_apply, halfQ, v, q, hq00, hq01, hq0j]
  · fin_cases j <;> simp [endMat_apply, halfQ, v, q, hq10, hq11, hq1j]
  · fin_cases j <;> simp [endMat_apply, halfQ, v, q, hq21, hq22, hq2j]
  · fin_cases j <;> simp [endMat_apply, halfQ, v, q, hq31, hq32, hq33, hq3j]
  · fin_cases j <;> simp [endMat_apply, halfQ, v, q, hq41, hq42, hq43, hq44, hq45, hq46]
  · fin_cases j <;> simp [endMat_apply, halfQ, v, q, hq53, hq54, hq55, hq56]
  · fin_cases j <;> simp [endMat_apply, halfQ, v]

/-- **Case 3 (`t = 1/2`)**: Explicit linear isomorphism
$\mathcal{T}(\frac{1}{2})(\mathfrak{g}_I(\alpha)) \simeq K^{16}$ for all $\alpha \in K$
(`main.tex:592, 642`). -/
def tDerivationHalfEquiv (α : K) :
    tDerivationSubmodule (gI α) (2 : K)⁻¹ ≃ₗ[K] (Fin 16 → K) := by
  have hs : (1 - 2 * (2 : K)⁻¹ : K) = 0 := by field_simp [two_ne_zero]; ring
  refine (tDerivationEquivTPair α (2 : K)⁻¹).trans
    { toFun := fun X ↦
        ![X.1.2.1, X.1.2.2 0, X.1.2.2 1,
          X.1.1 (Pi.single 0 1) 2, X.1.1 (Pi.single 0 1) 3, X.1.1 (Pi.single 0 1) 4,
          X.1.1 (Pi.single 0 1) 5, X.1.1 (Pi.single 1 1) 5, X.1.1 (Pi.single 2 1) 5,
          X.1.1 (Pi.single 0 1) 6, X.1.1 (Pi.single 1 1) 6, X.1.1 (Pi.single 2 1) 6,
          X.1.1 (Pi.single 3 1) 6, X.1.1 (Pi.single 4 1) 6, X.1.1 (Pi.single 5 1) 6,
          X.1.1 (Pi.single 6 1) 6]
      invFun := fun v ↦
        ⟨(halfQ α v, (v 0, halfF α v)), fun x y ↦ by simpa [hs] using halfQ_mem α v x y⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun X ↦ by
        have hX0 : ∀ x y, (-qcMap X.1.2.1 X.1.2.2) (gI α x y) =
            gI α (X.1.1 x) y + gI α x (X.1.1 y) := fun x y ↦ by simpa [hs] using X.2 x y
        rcases half_characterization α X.1.1 X.1.2.1 X.1.2.2 hX0 with ⟨hQ, hf⟩
        exact Subtype.ext (Prod.ext hQ.symm (Prod.ext rfl hf.symm))
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp [halfQ, halfF] }

/-- For every $\alpha \in K$ (including $\alpha = 0$),
$\dim \mathcal{T}(\frac{1}{2})(\mathfrak{g}_I(\alpha)) = 16$ (`main.tex:592, 642`). -/
theorem finrank_tDerivation_half (α : K) :
    Module.finrank K (tDerivationSubmodule (gI α) (2 : K)⁻¹) = 16 := by
  rw [(tDerivationHalfEquiv α).finrank_eq, Module.finrank_fin_fun]

end TDerivationReduction

end Papers.arxiv_2402_06924

end
