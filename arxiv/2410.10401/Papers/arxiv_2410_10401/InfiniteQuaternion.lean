module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Surbhi and Geetha Venkataraman,
"Infinite groups with isomorphic power graph and commuting graph", arXiv:2410.10401 (v1),
https://arxiv.org/abs/2410.10401v1. Original paper copyright (c) 2024 Surbhi and Geetha
Venkataraman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2410_10401.Groups

/-!
# The Infinite Quaternion Group $Q_\infty \le \mathrm{GL}(2, \mathbb{C})$ and Lemma 5

This module formalizes the concrete matrix realization of the infinite quaternion group
$Q_\infty \le \mathrm{GL}(2, \mathbb{C})$ and all five parts of Lemma 5
in Section 3 ("Infinite Groups") of Surbhi and Geetha Venkataraman, *Infinite groups with
isomorphic power graph and commuting graph*, `arXiv:2410.10401v1`:

- Concrete matrices `InfiniteQuaternion.diagElem` ($x_a = \mathrm{diag}(a, a^{-1})$ for
  $a \in \mathbb{C}^\times$), `InfiniteQuaternion.diagSubgroup` ($G$), `InfiniteQuaternion.matJ`
  ($j$ with off-diagonal entries $i$, satisfying $j^2 = -I$ and $j x_a j^{-1} = x_{a^{-1}}$),
  the subgroup `InfiniteQuaternion.InfiniteQuaternionGroup` ($Q_\infty = G\langle j \rangle$),
  and `InfiniteQuaternion.InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic` identifying
  $Q_\infty$ with `GeneralizedDicyclic ℂˣ (-1)`.
- All five parts of Lemma 5, including the repaired cyclic-subgroup
  formula $\langle x_a j \rangle = \{I, -I, x_a j, x_{-a} j\}$, the exact characterization
  $\langle x_a j \rangle = \{I, -I, x_a j, x_{a^{-1}} j\} \iff a^2 = -1$, explicit
  counterexamples at $a = 1$ and $a = 2$, embeddings of all dicyclic groups $Q_{4m}$ ($m \ge 1$),
  and the embedding of $Q_{2^\infty}$ into $Q_\infty$ via `Rat.pruferTowerHom`.

## Main declarations

* `InfiniteQuaternion.diagElem`, `InfiniteQuaternion.diagElemHom`,
  `InfiniteQuaternion.diagSubgroup`, `InfiniteQuaternion.matJ`,
  `InfiniteQuaternion.InfiniteQuaternionGroup`,
  `InfiniteQuaternion.InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic`.
* `InfiniteQuaternion.mem_infiniteQuaternionGroup_iff`,
  `InfiniteQuaternion.existsUnique_diagElem_mul_matJ_pow`,
  `InfiniteQuaternion.exists_eq_diagElem_mul_matJ_pow`,
  `InfiniteQuaternion.orderOf_diagElem_eq_iff_isPrimitiveRoot`,
  `InfiniteQuaternion.orderOf_diagElem_sub_eq_iff_isPrimitiveRoot`,
  `InfiniteQuaternion.isOfFinOrder_and_orderOf_diagElem_eq_iff`.
* `InfiniteQuaternion.orderOf_diagElem_mul_matJ`,
  `InfiniteQuaternion.orderOf_diagElem_mul_matJ_sub`,
  `InfiniteQuaternion.zpowers_diagElem_mul_matJ_coe`,
  `InfiniteQuaternion.zpowers_diagElem_mul_matJ_sub_coe`,
  `InfiniteQuaternion.zpowers_diagElem_mul_matJ_eq_inv_set_iff`,
  `InfiniteQuaternion.zpowers_diagElem_mul_matJ_sub_eq_inv_set_iff`,
  `InfiniteQuaternion.zpowers_diagElem_one_mul_matJ_ne_inv_set`,
  `InfiniteQuaternion.diagElem_neg_one_mul_matJ_mem_zpowers_one`,
  `InfiniteQuaternion.diagElem_neg_one_mul_matJ_notMem_one_inv_set`,
  `InfiniteQuaternion.ncard_diagElem_one_inv_set`,
  `InfiniteQuaternion.natCard_zpowers_diagElem_one_mul_matJ`,
  `InfiniteQuaternion.diagElem_inv_two_mul_matJ_notMem_zpowers`.
* `InfiniteQuaternion.exists_subgroup_infiniteQuaternionGroup_mulEquiv_quaternionGroup`,
  `InfiniteQuaternion.pruferTwoToComplexUnits`,
  `InfiniteQuaternion.locallyQuaternionToInfiniteQuaternion`,
  `InfiniteQuaternion.exists_subgroup_infiniteQuaternionGroup_mulEquiv_locallyQuaternionGroup`.

## Source correspondence

* `arXiv:2410.10401v1`, Section 3, Matrix definitions and Lemma 5 (`\label{q_infinity_prop}`,
  lines 308–330):
  * Matrix group $Q_\infty = G\langle j \rangle \le \mathrm{GL}(2, \mathbb{C})$:
    `InfiniteQuaternion.diagElem`, `InfiniteQuaternion.diagSubgroup`, `InfiniteQuaternion.matJ`,
    `InfiniteQuaternion.InfiniteQuaternionGroup`,
    `InfiniteQuaternion.InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic`.
  * Lemma 5(i): `InfiniteQuaternion.mem_infiniteQuaternionGroup_iff`,
    `InfiniteQuaternion.existsUnique_diagElem_mul_matJ_pow`,
    `InfiniteQuaternion.exists_eq_diagElem_mul_matJ_pow`.
  * Lemma 5(ii): `InfiniteQuaternion.orderOf_diagElem_eq_iff_isPrimitiveRoot`,
    `InfiniteQuaternion.orderOf_diagElem_sub_eq_iff_isPrimitiveRoot`,
    `InfiniteQuaternion.isOfFinOrder_and_orderOf_diagElem_eq_iff`.
  * Lemma 5(iii): `InfiniteQuaternion.orderOf_diagElem_mul_matJ`,
    `InfiniteQuaternion.orderOf_diagElem_mul_matJ_sub`,
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_coe`,
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_sub_coe`,
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_eq_inv_set_iff`,
    `InfiniteQuaternion.zpowers_diagElem_mul_matJ_sub_eq_inv_set_iff`,
    `InfiniteQuaternion.zpowers_diagElem_one_mul_matJ_ne_inv_set`,
    `InfiniteQuaternion.diagElem_neg_one_mul_matJ_mem_zpowers_one`,
    `InfiniteQuaternion.diagElem_neg_one_mul_matJ_notMem_one_inv_set`,
    `InfiniteQuaternion.ncard_diagElem_one_inv_set`,
    `InfiniteQuaternion.natCard_zpowers_diagElem_one_mul_matJ`,
    `InfiniteQuaternion.diagElem_inv_two_mul_matJ_notMem_zpowers`.
  * Lemma 5(iv):
    `InfiniteQuaternion.exists_subgroup_infiniteQuaternionGroup_mulEquiv_quaternionGroup`.
  * Lemma 5(v): `InfiniteQuaternion.pruferTwoToComplexUnits`,
    `InfiniteQuaternion.locallyQuaternionToInfiniteQuaternion`,
    `InfiniteQuaternion.exists_subgroup_infiniteQuaternionGroup_mulEquiv_locallyQuaternionGroup`.

## Formalization Notes

* **Lemma 5(iii) (`\label{q_infinity_prop}`, line 321)**: The preprint states that
  $\langle x_a j \rangle = \{I, -I, x_a j, x_{a^{-1}} j\}$ for $a \in \mathbb{C}^\times$. Because
  $(x_a j)^2 = -I$, the third power is $(x_a j)^3 = (-I)(x_a j) = x_{-a} j$, so the cyclic subgroup
  actually equals $\{I, -I, x_a j, x_{-a} j\}$ (`zpowers_diagElem_mul_matJ_coe`). It coincides with
  the literal set $\{I, -I, x_a j, x_{a^{-1}} j\}$ if and only if $a^2 = -1$
  (`zpowers_diagElem_mul_matJ_eq_inv_set_iff`); for instance, at $a = 1$ the literal set collapses
  to $\{I, -I, j\}$ of cardinality $3$ (`ncard_diagElem_one_inv_set`,
  `zpowers_diagElem_one_mul_matJ_ne_inv_set`), and at $a = 2$ one has
  $x_{2^{-1}} j \notin \langle x_2 j \rangle$ (`diagElem_inv_two_mul_matJ_notMem_zpowers`).
-/

@[expose] public section

namespace Papers.arxiv_2410_10401

open scoped GeneralizedDicyclic Papers.arxiv_2410_10401

/-- `(-1 : ℂˣ) ^ 2 = 1` in `ℂˣ`. -/
scoped instance instFactNegOneSqEqOneComplexUnits :
    Fact ((-1 : ℂˣ) ^ 2 = 1) := ⟨by ext; norm_num⟩

namespace InfiniteQuaternion

/-- Underlying $2 \times 2$ diagonal matrix $\mathrm{diag}(a, a^{-1})$ for `a : ℂˣ`. -/
noncomputable def diagMatrix (a : ℂˣ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => (a : ℂ)
    | 1, 1 => ((a⁻¹ : ℂˣ) : ℂ)
    | _, _ => 0

private lemma diagMatrix_one : diagMatrix 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma diagMatrix_mul (a b : ℂˣ) : diagMatrix a * diagMatrix b = diagMatrix (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (b⁻¹ : ℂˣ)]

/-- Diagonal matrix element $x_a = \mathrm{diag}(a, a^{-1}) \in \mathrm{GL}(2, \mathbb{C})$ for
`a : ℂˣ`. -/
noncomputable def diagElem (a : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := diagMatrix a
  inv := diagMatrix a⁻¹
  val_inv := by rw [diagMatrix_mul, mul_inv_cancel, diagMatrix_one]
  inv_val := by rw [diagMatrix_mul, inv_mul_cancel, diagMatrix_one]

/-- Unfolding equation for the underlying $2 \times 2$ matrix of `InfiniteQuaternion.diagElem`. -/
theorem diagElem_def (a : ℂˣ) :
    (diagElem a : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => (a : ℂ)
        | 1, 1 => ((a⁻¹ : ℂˣ) : ℂ)
        | _, _ => 0 := rfl

@[simp, grind =]
theorem diagElem_apply_zero_zero (a : ℂˣ) :
    (diagElem a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (a : ℂ) := rfl

@[simp, grind =]
theorem diagElem_apply_zero_one (a : ℂˣ) :
    (diagElem a : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl

@[simp, grind =]
theorem diagElem_apply_one_zero (a : ℂˣ) :
    (diagElem a : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl

@[simp, grind =]
theorem diagElem_apply_one_one (a : ℂˣ) :
    (diagElem a : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((a⁻¹ : ℂˣ) : ℂ) := rfl

/-- Group homomorphism `a ↦ diagElem a` from `ℂˣ` into `GL(2, ℂ)`. -/
noncomputable def diagElemHom : ℂˣ →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun := diagElem
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagElem, diagMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (b⁻¹ : ℂˣ)]

/-- Unfolding equation for `InfiniteQuaternion.diagElemHom`. -/
theorem diagElemHom_def (a : ℂˣ) : diagElemHom a = diagElem a := rfl

@[simp, grind =] theorem diagElemHom_apply (a : ℂˣ) : diagElemHom a = diagElem a := rfl
@[simp, grind =] theorem diagElem_one : diagElem 1 = 1 := diagElemHom.map_one

@[simp, grind =]
theorem diagElem_mul (a b : ℂˣ) : diagElem a * diagElem b = diagElem (a * b) :=
  (diagElemHom.map_mul a b).symm

@[simp, grind =]
theorem diagElem_inv (a : ℂˣ) : (diagElem a)⁻¹ = diagElem a⁻¹ := (diagElemHom.map_inv a).symm

@[simp, grind =]
theorem diagElem_pow (a : ℂˣ) (n : ℕ) : diagElem a ^ n = diagElem (a ^ n) :=
  (diagElemHom.map_pow a n).symm

@[simp, grind =]
theorem diagElem_zpow (a : ℂˣ) (n : ℤ) : diagElem a ^ n = diagElem (a ^ n) :=
  (diagElemHom.map_zpow a n).symm

/-- `InfiniteQuaternion.diagElem` is injective. -/
theorem diagElem_injective : Function.Injective diagElem := fun _ _ h ↦
  Units.ext (congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ ↦
    (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h)

@[simp, grind =]
theorem diagElem_inj {a b : ℂˣ} : diagElem a = diagElem b ↔ a = b := diagElem_injective.eq_iff

/-- `diagElem (-1)` equals `-1` in `GL(2, ℂ)`. -/
@[simp, grind =]
theorem diagElem_neg_one_eq_neg_one : diagElem (-1) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `diagElem (-a)` equals `-diagElem a` in `GL(2, ℂ)`. -/
theorem diagElem_neg (a : ℂˣ) : diagElem (-a) = -diagElem a := by
  rw [neg_eq_neg_one_mul, ← diagElem_mul, diagElem_neg_one_eq_neg_one, neg_one_mul]

/-- The abelian diagonal subgroup $G = \{x_a \mid a \in \mathbb{C}^\times\} \le \mathrm{GL}(2,
\mathbb{C})$. -/
noncomputable def diagSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  diagElemHom.range

/-- Unfolding equation for `InfiniteQuaternion.diagSubgroup`. -/
theorem diagSubgroup_def : diagSubgroup = diagElemHom.range := rfl

theorem mem_diagSubgroup_iff {g : Matrix.GeneralLinearGroup (Fin 2) ℂ} :
    g ∈ diagSubgroup ↔ ∃ a : ℂˣ, g = diagElem a := by
  simp only [diagSubgroup, MonoidHom.mem_range, diagElemHom_apply, eq_comm]

/-- Underlying $2 \times 2$ off-diagonal matrix $\begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}$. -/
noncomputable def jMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 1 => Complex.I
    | 1, 0 => Complex.I
    | _, _ => 0

private lemma jMatrix_mul_jMatrix : jMatrix * jMatrix = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The off-diagonal quaternion generator $j = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} \in
\mathrm{GL}(2, \mathbb{C})$. -/
noncomputable def matJ : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := jMatrix
  inv := -jMatrix
  val_inv := by rw [mul_neg, jMatrix_mul_jMatrix, neg_neg]
  inv_val := by rw [neg_mul, jMatrix_mul_jMatrix, neg_neg]

/-- Unfolding equation for the underlying $2 \times 2$ matrix of `InfiniteQuaternion.matJ`. -/
theorem matJ_def :
    (matJ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 1 => Complex.I
        | 1, 0 => Complex.I
        | _, _ => 0 := rfl

@[simp, grind =] theorem matJ_apply_zero_zero : (matJ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := rfl

@[simp, grind =]
theorem matJ_apply_zero_one : (matJ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Complex.I := rfl

@[simp, grind =]
theorem matJ_apply_one_zero : (matJ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = Complex.I := rfl

@[simp, grind =] theorem matJ_apply_one_one : (matJ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := rfl

/-- `matJ ^ 2 = -1` in `GL(2, ℂ)`. -/
@[simp, grind =]
theorem matJ_sq : matJ ^ 2 = -1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [matJ, jMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matJ⁻¹ = -matJ` in `GL(2, ℂ)`. -/
@[simp, grind =]
theorem matJ_inv : matJ⁻¹ = -matJ :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, matJ_sq, neg_neg])

private lemma neg_I_mul_mul_I (z : ℂ) : -(Complex.I * z * Complex.I) = z := by
  calc -(Complex.I * z * Complex.I) = -(Complex.I ^ 2) * z := by ring
    _ = z := by simp

/-- Conjugation relation $j x_a j^{-1} = x_{a^{-1}}$ in $\mathrm{GL}(2, \mathbb{C})$. -/
@[grind =]
theorem matJ_mul_diagElem_mul_matJ_inv (a : ℂˣ) :
    matJ * diagElem a * matJ⁻¹ = diagElem a⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagElem, diagMatrix, matJ, jMatrix, Matrix.mul_apply, Fin.sum_univ_two, neg_I_mul_mul_I]

/-- Right conjugation relation $j^{-1} x_a j = x_a^{-1}$ in $\mathrm{GL}(2, \mathbb{C})$. -/
@[grind =]
theorem matJ_inv_mul_diagElem_mul_matJ (a : ℂˣ) :
    matJ⁻¹ * diagElem a * matJ = (diagElem a)⁻¹ := by
  rw [diagElem_inv]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagElem, diagMatrix, matJ, jMatrix, Matrix.mul_apply, Fin.sum_univ_two, neg_I_mul_mul_I]

/-- `matJ` does not lie in the diagonal subgroup `diagSubgroup`. -/
theorem matJ_notMem_diagSubgroup : matJ ∉ diagSubgroup := by
  rw [mem_diagSubgroup_iff]; rintro ⟨a, ha⟩
  have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ ↦
    (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ha
  simp only [matJ_apply_zero_zero, diagElem_apply_zero_zero] at h00
  exact a.ne_zero h00.symm

/-- The **infinite quaternion group** $Q_\infty = G\langle j \rangle \le \mathrm{GL}(2,
\mathbb{C})$. -/
noncomputable def InfiniteQuaternionGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  diagSubgroup ⊔ Subgroup.zpowers matJ

/-- Unfolding equation for `InfiniteQuaternion.InfiniteQuaternionGroup`. -/
theorem InfiniteQuaternionGroup_def :
    InfiniteQuaternionGroup = diagSubgroup ⊔ Subgroup.zpowers matJ := rfl

theorem diagElem_mem_infiniteQuaternionGroup (a : ℂˣ) : diagElem a ∈ InfiniteQuaternionGroup :=
  Subgroup.mem_sup_left ⟨a, rfl⟩

theorem matJ_mem_infiniteQuaternionGroup : matJ ∈ InfiniteQuaternionGroup :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers matJ)

theorem diagElem_mul_matJ_mem_infiniteQuaternionGroup (a : ℂˣ) :
    diagElem a * matJ ∈ InfiniteQuaternionGroup :=
  mul_mem (diagElem_mem_infiniteQuaternionGroup a) matJ_mem_infiniteQuaternionGroup

/-- `(-1 : ℂˣ)` has multiplicative order `2`. -/
@[grind =]
theorem orderOf_neg_one_complexUnits : orderOf (-1 : ℂˣ) = 2 := by
  refine orderOf_eq_prime Fact.out fun h ↦ ?_
  have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h; norm_num at hv

/-- Injective group homomorphism from `GeneralizedDicyclic ℂˣ (-1)` into `GL(2, ℂ)` sending
`rot a ↦ diagElem a` and `xa a ↦ diagElem a * matJ`. -/
noncomputable def generalizedDicyclicToGL :
    GeneralizedDicyclic ℂˣ (-1) →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  GeneralizedDicyclic.liftHom diagElemHom matJ
    (by rw [matJ_sq, diagElemHom_apply, diagElem_neg_one_eq_neg_one])
    matJ_inv_mul_diagElem_mul_matJ

@[simp, grind =]
theorem generalizedDicyclicToGL_rot (a : ℂˣ) :
    generalizedDicyclicToGL (GeneralizedDicyclic.rot a) = diagElem a := rfl

@[simp, grind =]
theorem generalizedDicyclicToGL_xa (a : ℂˣ) :
    generalizedDicyclicToGL (GeneralizedDicyclic.xa a) = diagElem a * matJ := rfl

/-- `generalizedDicyclicToGL` is injective. -/
theorem generalizedDicyclicToGL_injective : Function.Injective generalizedDicyclicToGL :=
  GeneralizedDicyclic.liftHom_injective _ _ diagElem_injective matJ_notMem_diagSubgroup

/-- The image of `generalizedDicyclicToGL` equals `InfiniteQuaternionGroup`. -/
theorem range_generalizedDicyclicToGL :
    generalizedDicyclicToGL.range = InfiniteQuaternionGroup := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨a | a, rfl⟩
    exacts [diagElem_mem_infiniteQuaternionGroup a, diagElem_mul_matJ_mem_infiniteQuaternionGroup a]
  · rintro _ ⟨a, rfl⟩; exact ⟨GeneralizedDicyclic.rot a, rfl⟩
  · rw [Subgroup.zpowers_le]; exact ⟨GeneralizedDicyclic.xa 1, by simp⟩

/-- Explicit group isomorphism identifying `InfiniteQuaternionGroup` ($Q_\infty$) with
`GeneralizedDicyclic ℂˣ (-1)`, sending `⟨diagElem a, _⟩ ↦ rot a` and
`⟨diagElem a * matJ, _⟩ ↦ xa a`. -/
noncomputable def InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic :
    InfiniteQuaternionGroup ≃* GeneralizedDicyclic ℂˣ (-1) :=
  ((MulEquiv.ofBijective generalizedDicyclicToGL.rangeRestrict
    ⟨fun _ _ h ↦ generalizedDicyclicToGL_injective (congrArg Subtype.val h),
      generalizedDicyclicToGL.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr range_generalizedDicyclicToGL)).symm

/-- Unfolding equation for `InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm`. -/
theorem InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic_def
    (g : GeneralizedDicyclic ℂˣ (-1)) :
    ((InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm g : InfiniteQuaternionGroup) :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) = generalizedDicyclicToGL g := rfl

@[simp, grind =]
theorem InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic_symm_rot (a : ℂˣ) :
    (InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm (GeneralizedDicyclic.rot a) :
      InfiniteQuaternionGroup) = ⟨diagElem a, diagElem_mem_infiniteQuaternionGroup a⟩ := rfl

@[simp, grind =]
theorem InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic_symm_xa (a : ℂˣ) :
    (InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm (GeneralizedDicyclic.xa a) :
      InfiniteQuaternionGroup) =
      ⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩ := rfl

@[simp, grind =]
theorem InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic_diagElem (a : ℂˣ)
    (ha : diagElem a ∈ InfiniteQuaternionGroup) :
    InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic ⟨diagElem a, ha⟩ =
      GeneralizedDicyclic.rot a :=
  InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.toEquiv.eq_symm_apply.mp rfl

@[simp, grind =]
theorem InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic_diagElem_mul_matJ (a : ℂˣ)
    (ha : diagElem a * matJ ∈ InfiniteQuaternionGroup) :
    InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic ⟨diagElem a * matJ, ha⟩ =
      GeneralizedDicyclic.xa a :=
  InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.toEquiv.eq_symm_apply.mp rfl

/-! #### Lemma 5(i): Coset Normal Form in $Q_\infty$ -/

/-- An element `g : GL(2, ℂ)` belongs to `InfiniteQuaternionGroup` ($Q_\infty$) if and only if
`g = diagElem a * matJ ^ α` for some `a : ℂˣ` and `α ∈ {0, 1}`. -/
theorem mem_infiniteQuaternionGroup_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    g ∈ InfiniteQuaternionGroup ↔
      ∃ (a : ℂˣ) (α : ℕ), (α = 0 ∨ α = 1) ∧ g = diagElem a * matJ ^ α := by
  rw [← range_generalizedDicyclicToGL, MonoidHom.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨a | a, rfl⟩
    exacts [⟨a, 0, Or.inl rfl, by simp⟩, ⟨a, 1, Or.inr rfl, by simp⟩]
  · rintro ⟨a, α, rfl | rfl, rfl⟩
    exacts [⟨GeneralizedDicyclic.rot a, by simp⟩, ⟨GeneralizedDicyclic.xa a, by simp⟩]

/-- Unique normal-form decomposition $g = x_a j^\alpha$ with $(a, \alpha) \in \mathbb{C}^\times
\times \mathrm{Fin}\,2$ for every $g \in Q_\infty$. -/
theorem existsUnique_diagElem_mul_matJ_pow {g : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hg : g ∈ InfiniteQuaternionGroup) :
    ∃! p : ℂˣ × Fin 2, g = diagElem p.1 * matJ ^ (p.2 : ℕ) := by
  obtain ⟨u, rfl⟩ := (range_generalizedDicyclicToGL ▸ hg)
  rcases u with a | a
  · refine ⟨(a, 0), by simp, fun ⟨b, ⟨α, hα⟩⟩ heq ↦ ?_⟩
    interval_cases α
    · simp only [generalizedDicyclicToGL_rot, pow_zero, mul_one, diagElem_inj] at heq
      exact Prod.ext heq.symm rfl
    · simp only [generalizedDicyclicToGL_rot, pow_one] at heq
      exact False.elim (GeneralizedDicyclic.rot_ne_xa a b (generalizedDicyclicToGL_injective heq))
  · refine ⟨(a, 1), by simp, fun ⟨b, ⟨α, hα⟩⟩ heq ↦ ?_⟩
    interval_cases α
    · simp only [generalizedDicyclicToGL_xa, pow_zero, mul_one] at heq
      exact False.elim (GeneralizedDicyclic.xa_ne_rot a b (generalizedDicyclicToGL_injective heq))
    · simp only [generalizedDicyclicToGL_xa, pow_one, mul_left_inj, diagElem_inj] at heq
      exact Prod.ext heq.symm rfl

/-- Normal-form decomposition inside the subgroup carrier `InfiniteQuaternionGroup`. -/
theorem exists_eq_diagElem_mul_matJ_pow (g : InfiniteQuaternionGroup) :
    ∃ (a : ℂˣ) (α : ℕ), (α = 0 ∨ α = 1) ∧
      (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) = diagElem a * matJ ^ α :=
  (mem_infiniteQuaternionGroup_iff g.1).mp g.2

/-! #### Lemma 5(ii): Finite Order of $x_a$ and Primitive Roots of Unity -/

/-- The order of `diagElem a` in `GL(2, ℂ)` equals the multiplicative order of `a` in `ℂˣ`. -/
@[simp]
theorem orderOf_diagElem (a : ℂˣ) : orderOf (diagElem a) = orderOf a :=
  orderOf_injective diagElemHom diagElem_injective a

/-- For positive `n : ℕ`, `diagElem a` has order `n` if and only if `(a : ℂ)` is a primitive `n`-th
root of unity. -/
theorem orderOf_diagElem_eq_iff_isPrimitiveRoot {a : ℂˣ} {n : ℕ} (hn : 0 < n) :
    orderOf (diagElem a) = n ↔ IsPrimitiveRoot (a : ℂ) n := by
  rw [orderOf_diagElem, ← orderOf_units, orderOf_eq_iff hn, IsPrimitiveRoot.iff_def]
  refine and_congr_right fun han ↦ ⟨fun hmin l hl ↦ ?_, fun hdvd m hmn hm0 hpow ↦ ?_⟩
  · have hmod : (a : ℂ) ^ (l % n) = 1 := by
      have h1 : (a : ℂ) ^ (l % n + n * (l / n)) = 1 := by rwa [Nat.mod_add_div]
      rwa [pow_add, pow_mul, han, one_pow, mul_one] at h1
    by_cases h0 : l % n = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact False.elim (hmin (l % n) (Nat.mod_lt l hn) (Nat.pos_of_ne_zero h0) hmod)
  · exact not_le_of_gt hmn (Nat.le_of_dvd hm0 (hdvd m hpow))

/-- Subgroup-carrier version of `orderOf_diagElem_eq_iff_isPrimitiveRoot` inside
`InfiniteQuaternionGroup`. -/
theorem orderOf_diagElem_sub_eq_iff_isPrimitiveRoot {a : ℂˣ} {n : ℕ} (hn : 0 < n) :
    orderOf (⟨diagElem a, diagElem_mem_infiniteQuaternionGroup a⟩ : InfiniteQuaternionGroup) = n ↔
      IsPrimitiveRoot (a : ℂ) n := by
  rw [← Subgroup.orderOf_coe, orderOf_diagElem_eq_iff_isPrimitiveRoot hn]

/-- Combined finite-order characterization of `orderOf (diagElem a) = n` without a separate
positivity side-condition on `n` on the left-hand side. -/
theorem isOfFinOrder_and_orderOf_diagElem_eq_iff {a : ℂˣ} {n : ℕ} :
    IsOfFinOrder (diagElem a) ∧ orderOf (diagElem a) = n ↔
      0 < n ∧ IsPrimitiveRoot (a : ℂ) n := by
  rw [← orderOf_pos_iff]
  exact ⟨fun ⟨hp, rfl⟩ ↦ ⟨hp, (orderOf_diagElem_eq_iff_isPrimitiveRoot hp).mp rfl⟩,
    fun ⟨hn, hprim⟩ ↦
      have hord := (orderOf_diagElem_eq_iff_isPrimitiveRoot hn).mpr hprim
      ⟨hord ▸ hn, hord⟩⟩

/-! #### Lemma 5(iii): Order $4$, Repaired Subgroup $\langle x_a j \rangle$, and Counterexamples -/

/-- For every `a : ℂˣ`, `diagElem a * matJ` has order `4` in `GL(2, ℂ)`. -/
@[simp]
theorem orderOf_diagElem_mul_matJ (a : ℂˣ) : orderOf (diagElem a * matJ) = 4 := by
  rw [← generalizedDicyclicToGL_xa,
    orderOf_injective generalizedDicyclicToGL generalizedDicyclicToGL_injective,
    GeneralizedDicyclic.orderOf_xa orderOf_neg_one_complexUnits a]

/-- Subgroup version of `orderOf_diagElem_mul_matJ` inside `InfiniteQuaternionGroup`. -/
@[grind =]
theorem orderOf_diagElem_mul_matJ_sub (a : ℂˣ) :
    orderOf (⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩ :
      InfiniteQuaternionGroup) = 4 := by
  rw [← Subgroup.orderOf_coe, orderOf_diagElem_mul_matJ]

/-- For every `a : ℂˣ`, the cyclic subgroup generated by `diagElem a * matJ` has underlying set
`{1, -1, diagElem a * matJ, diagElem (-a) * matJ}`. -/
theorem zpowers_diagElem_mul_matJ_coe (a : ℂˣ) :
    (Subgroup.zpowers (diagElem a * matJ) : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) =
      {1, -1, diagElem a * matJ, diagElem (-a) * matJ} := by
  have himg : (Subgroup.zpowers (diagElem a * matJ) : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) =
      generalizedDicyclicToGL ''
        (Subgroup.zpowers (GeneralizedDicyclic.xa a : GeneralizedDicyclic ℂˣ (-1)) :
          Set (GeneralizedDicyclic ℂˣ (-1))) := by
    ext g; simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨GeneralizedDicyclic.xa a ^ k, ⟨k, rfl⟩,
        by rw [map_zpow, generalizedDicyclicToGL_xa, hk]⟩
    · rintro ⟨_, ⟨k, hk⟩, hmap⟩
      exact ⟨k, by rw [← hmap, ← hk, map_zpow, generalizedDicyclicToGL_xa]⟩
  rw [himg, GeneralizedDicyclic.zpowers_xa_coe orderOf_neg_one_complexUnits a]
  simp [Set.image_insert_eq]

/-- Subgroup-carrier version of `zpowers_diagElem_mul_matJ_coe` inside `InfiniteQuaternionGroup`. -/
theorem zpowers_diagElem_mul_matJ_sub_coe (a : ℂˣ) :
    (Subgroup.zpowers (⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩ :
      InfiniteQuaternionGroup) : Set InfiniteQuaternionGroup) =
      {1, ⟨-1, by rw [← diagElem_neg_one_eq_neg_one]; exact diagElem_mem_infiniteQuaternionGroup _⟩,
        ⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩,
        ⟨diagElem (-a) * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup (-a)⟩} := by
  ext ⟨g, hg⟩
  have hcoe : (⟨g, hg⟩ : InfiniteQuaternionGroup) ∈
      Subgroup.zpowers ⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩ ↔
      g ∈ Subgroup.zpowers (diagElem a * matJ) := by
    simp only [Subgroup.mem_zpowers_iff, Subtype.ext_iff, Subgroup.coe_zpow]
  rw [SetLike.mem_coe, hcoe, ← SetLike.mem_coe, zpowers_diagElem_mul_matJ_coe]
  simp [Subtype.ext_iff]

private lemma diagElem_mul_matJ_ne_one (a : ℂˣ) : diagElem a * matJ ≠ 1 := fun h ↦
  matJ_notMem_diagSubgroup (mem_diagSubgroup_iff.mpr
    ⟨a⁻¹, by rw [← diagElem_inv, inv_eq_of_mul_eq_one_right h]⟩)

private lemma diagElem_mul_matJ_ne_neg_one (a : ℂˣ) : diagElem a * matJ ≠ -1 := fun h ↦
  diagElem_mul_matJ_ne_one (-a) (by rw [diagElem_neg, neg_mul, h, neg_neg])

/-- Necessary and sufficient condition for `(Subgroup.zpowers (diagElem a * matJ) : Set _)` to
equal `{1, -1, diagElem a * matJ, diagElem a⁻¹ * matJ}`: this holds if and only if
`(a : ℂ) ^ 2 = -1`. -/
theorem zpowers_diagElem_mul_matJ_eq_inv_set_iff (a : ℂˣ) :
    (Subgroup.zpowers (diagElem a * matJ) : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) =
      {1, -1, diagElem a * matJ, diagElem a⁻¹ * matJ} ↔ (a : ℂ) ^ 2 = -1 := by
  rw [zpowers_diagElem_mul_matJ_coe]
  constructor
  · intro heq
    have hmem : diagElem (-a) * matJ ∈
        ({1, -1, diagElem a * matJ, diagElem a⁻¹ * matJ} :
          Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) := heq ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_left_inj, diagElem_inj] at hmem
    rcases hmem with h1 | hneg1 | hself | hinv
    · exact False.elim (diagElem_mul_matJ_ne_one (-a) h1)
    · exact False.elim (diagElem_mul_matJ_ne_neg_one (-a) hneg1)
    · have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hself
      simp only [Units.val_neg, neg_eq_self] at hv; exact False.elim (a.ne_zero hv)
    · have hmul : a * a = -1 := by
        calc a * a = -((-a) * a) := by rw [neg_mul, neg_neg]
          _ = -(a⁻¹ * a) := by rw [hinv]
          _ = -1 := by rw [inv_mul_cancel]
      simpa only [sq, Units.val_mul, Units.val_neg, Units.val_one] using
        congrArg (fun u : ℂˣ ↦ (u : ℂ)) hmul
  · intro ha2
    have hinv : a⁻¹ = -a := Units.ext (mul_left_cancel₀ a.ne_zero
      (by rw [Units.mul_inv, Units.val_neg, mul_neg, ← sq, ha2, neg_neg]))
    rw [hinv]

/-- Subgroup-carrier version of `zpowers_diagElem_mul_matJ_eq_inv_set_iff` inside
`InfiniteQuaternionGroup`. -/
theorem zpowers_diagElem_mul_matJ_sub_eq_inv_set_iff (a : ℂˣ) :
    (Subgroup.zpowers (⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩ :
      InfiniteQuaternionGroup) : Set InfiniteQuaternionGroup) =
      {1, ⟨-1, by rw [← diagElem_neg_one_eq_neg_one]; exact diagElem_mem_infiniteQuaternionGroup _⟩,
        ⟨diagElem a * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⟩,
        ⟨diagElem a⁻¹ * matJ, diagElem_mul_matJ_mem_infiniteQuaternionGroup a⁻¹⟩} ↔
      (a : ℂ) ^ 2 = -1 := by
  constructor
  · intro h
    rw [← zpowers_diagElem_mul_matJ_eq_inv_set_iff]; ext g
    by_cases hg : g ∈ InfiniteQuaternionGroup
    · simpa [zpowers_diagElem_mul_matJ_sub_coe, zpowers_diagElem_mul_matJ_coe,
        Subtype.ext_iff] using Set.ext_iff.mp h ⟨g, hg⟩
    · refine iff_of_false (fun hz ↦ hg (Subgroup.zpowers_le.mpr
        (diagElem_mul_matJ_mem_infiniteQuaternionGroup a) hz)) (fun hs ↦ hg ?_)
      rcases hs with rfl | rfl | rfl | rfl
      · exact one_mem _
      · rw [← diagElem_neg_one_eq_neg_one]; exact diagElem_mem_infiniteQuaternionGroup _
      · exact diagElem_mul_matJ_mem_infiniteQuaternionGroup a
      · exact diagElem_mul_matJ_mem_infiniteQuaternionGroup a⁻¹
  · intro ha2
    have hinv : a⁻¹ = -a := Units.ext (mul_left_cancel₀ a.ne_zero
      (by rw [Units.mul_inv, Units.val_neg, mul_neg, ← sq, ha2, neg_neg]))
    rw [hinv, zpowers_diagElem_mul_matJ_sub_coe]

/-- At `a = 1 : ℂˣ`, `Subgroup.zpowers (diagElem 1 * matJ)` differs from the set
`{1, -1, diagElem 1 * matJ, diagElem 1⁻¹ * matJ}`. -/
theorem zpowers_diagElem_one_mul_matJ_ne_inv_set :
    (Subgroup.zpowers (diagElem 1 * matJ) : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) ≠
      {1, -1, diagElem 1 * matJ, diagElem (1 : ℂˣ)⁻¹ * matJ} := by
  rw [ne_eq, zpowers_diagElem_mul_matJ_eq_inv_set_iff]; norm_num

/-- At `a = 1`, `diagElem (-1) * matJ` lies in `Subgroup.zpowers (diagElem 1 * matJ)`. -/
theorem diagElem_neg_one_mul_matJ_mem_zpowers_one :
    diagElem (-1) * matJ ∈ Subgroup.zpowers (diagElem 1 * matJ) := by
  rw [← SetLike.mem_coe, zpowers_diagElem_mul_matJ_coe]; simp

/-- At `a = 1`, `diagElem (-1) * matJ` does not belong to the set
`{1, -1, diagElem 1 * matJ, diagElem 1⁻¹ * matJ}`. -/
theorem diagElem_neg_one_mul_matJ_notMem_one_inv_set :
    diagElem (-1) * matJ ∉
      ({1, -1, diagElem 1 * matJ, diagElem (1 : ℂˣ)⁻¹ * matJ} :
        Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) := by
  simp only [inv_one, Set.mem_insert_iff, Set.mem_singleton_iff, mul_left_inj, diagElem_inj]
  rintro (h1 | hneg1 | heq | heq)
  · exact diagElem_mul_matJ_ne_one (-1) h1
  · exact diagElem_mul_matJ_ne_neg_one (-1) hneg1
  · have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) heq; norm_num at hv
  · have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) heq; norm_num at hv

/-- At `a = 1`, the set `{1, -1, diagElem 1 * matJ, diagElem 1⁻¹ * matJ}` has cardinality `3`
(since `1⁻¹ = 1`). -/
theorem ncard_diagElem_one_inv_set :
    Set.ncard ({1, -1, diagElem 1 * matJ, diagElem (1 : ℂˣ)⁻¹ * matJ} :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) = 3 := by
  have h1_ne_neg1 : (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) ≠ -1 := fun h ↦ by
    have hv := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ ↦
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    norm_num at hv
  have hmatJ_ne_one : matJ ≠ 1 := by simpa using diagElem_mul_matJ_ne_one 1
  have hmatJ_ne_neg1 : matJ ≠ -1 := by simpa using diagElem_mul_matJ_ne_neg_one 1
  have hset : ({1, -1, diagElem 1 * matJ, diagElem (1 : ℂˣ)⁻¹ * matJ} :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) = {1, -1, matJ} := by ext x; simp
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · exact hmatJ_ne_neg1.symm
  · simp [h1_ne_neg1, hmatJ_ne_one.symm]

/-- Meanwhile, `Subgroup.zpowers (diagElem 1 * matJ)` has cardinality `4`. -/
theorem natCard_zpowers_diagElem_one_mul_matJ :
    Nat.card (Subgroup.zpowers (diagElem 1 * matJ)) = 4 := by
  rw [Nat.card_zpowers, orderOf_diagElem_mul_matJ]

/-- For `a = 2 ∈ ℂˣ`, `diagElem a⁻¹ * matJ` does not belong to
`Subgroup.zpowers (diagElem a * matJ)`. -/
theorem diagElem_inv_two_mul_matJ_notMem_zpowers :
    diagElem (Units.mk0 (2 : ℂ) (by norm_num))⁻¹ * matJ ∉
      Subgroup.zpowers (diagElem (Units.mk0 (2 : ℂ) (by norm_num)) * matJ) := by
  let a : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  change diagElem a⁻¹ * matJ ∉ Subgroup.zpowers (diagElem a * matJ)
  rw [← SetLike.mem_coe, zpowers_diagElem_mul_matJ_coe]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_left_inj, diagElem_inj]
  rintro (h1 | hneg1 | heq | heq)
  · exact diagElem_mul_matJ_ne_one a⁻¹ h1
  · exact diagElem_mul_matJ_ne_neg_one a⁻¹ hneg1
  · have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) heq; simp [a] at hv; norm_num at hv
  · have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) heq; simp [a] at hv; norm_num at hv

/-! #### Lemma 5(iv): Embeddings of All Dicyclic Groups $Q_{4m}$ ($m > 0$) into $Q_\infty$ -/

/-- For every `m > 0`, `InfiniteQuaternionGroup` ($Q_\infty$) contains a subgroup isomorphic to
`QuaternionGroup m` ($Q_{4m}$). -/
theorem exists_subgroup_infiniteQuaternionGroup_mulEquiv_quaternionGroup {m : ℕ} (hm : 0 < m) :
    ∃ H : Subgroup InfiniteQuaternionGroup, Nonempty (H ≃* QuaternionGroup m) := by
  have hm2 : 2 * m ≠ 0 := by positivity
  have hprim := Complex.isPrimitiveRoot_exp (2 * m) hm2
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ)))
    (Complex.exp_ne_zero _)
  have hord_ζ : orderOf ζ = 2 * m := by rw [← orderOf_units]; exact hprim.eq_orderOf.symm
  have hζ_m : ζ ^ m = -1 := by
    have hsq_u : (ζ ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2, ← hord_ζ, pow_orderOf_eq_one]
    have hsq : ((ζ ^ m : ℂˣ) : ℂ) ^ 2 = 1 := by
      have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hsq_u
      simpa only [sq, Units.val_mul, Units.val_one] using hv
    have hne1 : ζ ^ m ≠ 1 := fun h1 ↦ by
      have hle := Nat.le_of_dvd hm (hord_ζ ▸ orderOf_dvd_of_pow_eq_one h1); omega
    rcases sq_eq_one_iff.mp hsq with hpos1 | hneg1
    · exact False.elim (hne1 (Units.ext hpos1))
    · exact Units.ext hneg1
  let c : InfiniteQuaternionGroup := ⟨diagElem ζ, diagElem_mem_infiniteQuaternionGroup ζ⟩
  let x : InfiniteQuaternionGroup := ⟨matJ, matJ_mem_infiniteQuaternionGroup⟩
  exact ⟨Subgroup.closure ({c, x} : Set InfiniteQuaternionGroup),
    ⟨closureMulEquivQuaternionGroup hm
      (by rw [← Subgroup.orderOf_coe, orderOf_diagElem, hord_ζ])
      (Subtype.ext (by dsimp only [c, x]; rw [Subgroup.coe_pow, Subgroup.coe_pow, matJ_sq,
        diagElem_pow, hζ_m, diagElem_neg_one_eq_neg_one]))
      (Subtype.ext (by dsimp only [c, x]; rw [Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv, Subgroup.coe_inv, matJ_mul_diagElem_mul_matJ_inv, diagElem_inv]))
      (fun ⟨k, hk⟩ ↦ matJ_notMem_diagSubgroup (mem_diagSubgroup_iff.mpr
        ⟨ζ ^ k, by simpa [c, x] using (congrArg Subtype.val hk).symm⟩))⟩⟩

/-! #### Lemma 5(v): Embedding $Q_{2^\infty}$ into $Q_\infty$ via `Rat.pruferTowerHom` -/

/-- Standard dyadic root-of-unity tower $k \mapsto \exp(2\pi i / 2^k) \in \mathbb{C}^\times$. -/
noncomputable def dyadicRootUnit (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ k)) (Complex.exp_ne_zero _)

/-- Unfolding equation for `InfiniteQuaternion.dyadicRootUnit`. -/
theorem dyadicRootUnit_def (k : ℕ) :
    (dyadicRootUnit k : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ k) := rfl

@[simp, grind =]
theorem dyadicRootUnit_zero : dyadicRootUnit 0 = 1 :=
  Units.ext (by rw [dyadicRootUnit_def, pow_zero, div_one, Complex.exp_two_pi_mul_I, Units.val_one])

@[simp, grind =]
theorem dyadicRootUnit_one : dyadicRootUnit 1 = -1 :=
  Units.ext (by
    rw [dyadicRootUnit_def, pow_one,
      show (2 * Real.pi * Complex.I / (2 : ℂ)) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, Units.val_neg, Units.val_one])

@[simp, grind =]
theorem dyadicRootUnit_succ_sq (k : ℕ) : dyadicRootUnit (k + 1) ^ 2 = dyadicRootUnit k := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, dyadicRootUnit_def, dyadicRootUnit_def, ← Complex.exp_nat_mul]
  congr 1; rw [pow_succ', Nat.cast_ofNat]
  have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp

/-- The sequence `k ↦ Additive.ofMul (dyadicRootUnit k)` forms a compatible `2`-divisible tower in
`Additive ℂˣ`. -/
theorem isPDivisibleTower_dyadicRootUnit :
    AddCommGroup.IsPDivisibleTower 2 (fun k ↦ Additive.ofMul (dyadicRootUnit k)) := by
  rw [AddCommGroup.isPDivisibleTower_iff]
  refine ⟨by rw [dyadicRootUnit_zero, ofMul_one], fun k ↦ ?_⟩
  change Additive.ofMul (dyadicRootUnit (k + 1) ^ 2) = Additive.ofMul (dyadicRootUnit k)
  rw [dyadicRootUnit_succ_sq]

/-- Canonical injective group homomorphism embedding `Multiplicative (Rat.PruferGroup 2)` into
`ℂˣ` as the $2$-power roots of unity via `Rat.pruferTowerHom Nat.prime_two`. -/
noncomputable def pruferTwoToComplexUnits : Multiplicative (Rat.PruferGroup 2) →* ℂˣ where
  toFun c := Additive.toMul
    (Rat.pruferTowerHom Nat.prime_two isPDivisibleTower_dyadicRootUnit (Multiplicative.toAdd c))
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, map_add]

/-- Unfolding equation for `InfiniteQuaternion.pruferTwoToComplexUnits`. -/
theorem pruferTwoToComplexUnits_def (c : Multiplicative (Rat.PruferGroup 2)) :
    pruferTwoToComplexUnits c = Additive.toMul
      (Rat.pruferTowerHom Nat.prime_two isPDivisibleTower_dyadicRootUnit
        (Multiplicative.toAdd c)) := rfl

@[simp, grind =]
theorem pruferTwoToComplexUnits_pruferTwoGen (k : ℕ) :
    pruferTwoToComplexUnits (pruferTwoGen k) = dyadicRootUnit k := by
  rw [pruferTwoToComplexUnits_def, pruferTwoGen_def, toAdd_ofAdd,
    Rat.pruferTowerHom_pruferStdTower_apply, toMul_ofMul]

/-- `pruferTwoToComplexUnits` sends `pruferTwoInvolution` to `-1 : ℂˣ`. -/
@[simp, grind =]
theorem pruferTwoToComplexUnits_pruferTwoInvolution :
    pruferTwoToComplexUnits pruferTwoInvolution = -1 := by
  rw [← pruferTwoGen_one, pruferTwoToComplexUnits_pruferTwoGen, dyadicRootUnit_one]

/-- `pruferTwoToComplexUnits` is injective. -/
theorem pruferTwoToComplexUnits_injective : Function.Injective pruferTwoToComplexUnits := by
  rw [injective_iff_map_eq_one]
  intro c hc
  by_contra hc_ne
  obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.mp isPGroup_multiplicative_pruferTwo) c
  have hr_ne : r ≠ 0 := fun h0 ↦ hc_ne (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
  let d := c ^ (2 ^ s)
  have hd_sq : d ^ 2 = 1 := by dsimp [d]; rw [← pow_mul, ← pow_succ, ← hr, pow_orderOf_eq_one]
  have hd_ne : d ≠ 1 := fun hd1 ↦ by
    have hle := Nat.le_of_dvd (pow_pos (by decide) s) (hr ▸ orderOf_dvd_of_pow_eq_one hd1)
    exact not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self s)) hle
  have hd_eq : d = pruferTwoInvolution := (sq_eq_one_pruferTwo_iff d).mp hd_sq |>.resolve_left hd_ne
  have hmap : pruferTwoToComplexUnits d = 1 := by dsimp [d]; rw [map_pow, hc, one_pow]
  rw [hd_eq, pruferTwoToComplexUnits_pruferTwoInvolution] at hmap
  have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hmap; norm_num at hv

/-- Canonical injective group homomorphism embedding `LocallyQuaternionGroup` ($Q_{2^\infty}$) into
`InfiniteQuaternionGroup` ($Q_\infty$). -/
noncomputable def locallyQuaternionToInfiniteQuaternion :
    LocallyQuaternionGroup →* InfiniteQuaternionGroup :=
  InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm.toMonoidHom.comp
    (GeneralizedDicyclic.map pruferTwoToComplexUnits pruferTwoToComplexUnits_pruferTwoInvolution)

/-- Unfolding equation for `InfiniteQuaternion.locallyQuaternionToInfiniteQuaternion`. -/
theorem locallyQuaternionToInfiniteQuaternion_def (g : LocallyQuaternionGroup) :
    locallyQuaternionToInfiniteQuaternion g =
      InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm
        (GeneralizedDicyclic.map pruferTwoToComplexUnits
          pruferTwoToComplexUnits_pruferTwoInvolution g) := rfl

@[simp, grind =]
theorem locallyQuaternionToInfiniteQuaternion_rot (c : Multiplicative (Rat.PruferGroup 2)) :
    (locallyQuaternionToInfiniteQuaternion (GeneralizedDicyclic.rot c) :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) = diagElem (pruferTwoToComplexUnits c) := rfl

@[simp, grind =]
theorem locallyQuaternionToInfiniteQuaternion_xa (c : Multiplicative (Rat.PruferGroup 2)) :
    (locallyQuaternionToInfiniteQuaternion (GeneralizedDicyclic.xa c) :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) = diagElem (pruferTwoToComplexUnits c) * matJ := rfl

/-- `locallyQuaternionToInfiniteQuaternion` is injective. -/
theorem locallyQuaternionToInfiniteQuaternion_injective :
    Function.Injective locallyQuaternionToInfiniteQuaternion :=
  InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.symm.injective.comp
    (GeneralizedDicyclic.map_injective pruferTwoToComplexUnits_pruferTwoInvolution
      pruferTwoToComplexUnits_injective)

/-- The locally quaternion group `LocallyQuaternionGroup` ($Q_{2^\infty}$) embeds as a subgroup of
`InfiniteQuaternionGroup` ($Q_\infty$). -/
theorem exists_subgroup_infiniteQuaternionGroup_mulEquiv_locallyQuaternionGroup :
    ∃ H : Subgroup InfiniteQuaternionGroup, Nonempty (H ≃* LocallyQuaternionGroup) :=
  ⟨locallyQuaternionToInfiniteQuaternion.range,
    ⟨(MulEquiv.ofBijective locallyQuaternionToInfiniteQuaternion.rangeRestrict
      ⟨fun _ _ hab ↦ locallyQuaternionToInfiniteQuaternion_injective (congrArg Subtype.val hab),
        locallyQuaternionToInfiniteQuaternion.rangeRestrict_surjective⟩).symm⟩⟩

end InfiniteQuaternion

end Papers.arxiv_2410_10401

end
