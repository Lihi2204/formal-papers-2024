module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei
   Zhang, Xin Wang, "Quantum Algorithm for Reversing Unknown Unitary Evolutions",
   arXiv:2403.04704, https://arxiv.org/abs/2403.04704. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_04704.ClockShift

/-!
# Parallel Complex Conjugation of Unknown Unitary Operators (Miyazaki et al. 2019)

This module proves from first principles under standard Lean axioms the parallel unitary complex
conjugation construction of Miyazaki–Soeda–Murao (2019), used in `arXiv:2403.04704` (`main.tex:637`,
`main.tex:800`, `main.tex:1186`) to implement $U^*$ for an unknown $d$-dimensional unitary $U$
using $d - 1$ parallel calls of $U$ and $d - 2$ ancillary qudits initialized in $\ket{0}_d$.

On the $d$-qudit space $(\mathbb{C}^d)^{\otimes d}$, the Levi-Civita vector $\varepsilon$ spans
the $1$-dimensional totally antisymmetric subspace and satisfies
$U^{\otimes d} \varepsilon = (\det U)\,\varepsilon$. Contracting the first qudit with $\bra{j}$
and normalizing by $1 / \sqrt{(d - 1)!}$ yields an isometry
$V : \mathbb{C}^d \to (\mathbb{C}^d)^{\otimes (d - 1)}$ satisfying
$U^{\otimes (d - 1)} V = (\det U)\, V U^*$. Extending the orthonormal columns of $V$ to a unitary
$W \in U(d^{d - 1})$ yields a fixed $U$-independent circuit
$W^\dagger U^{\otimes (d - 1)} W$ implementing $(\det U)\,U^*$ on $\ket{\varphi}_d \otimes
\ket{0}_d^{\otimes (d - 2)}$ (exact $U^*$ for $U \in SU(d)$).

## Main definitions

* `Papers.arxiv_2403_04704.tensorPowMatrix`: the $n$-fold tensor power $U^{\otimes n}$.
* `Papers.arxiv_2403_04704.leviCivita`: the totally antisymmetric Levi-Civita tensor
  $\varepsilon(f) \in \{-1, 0, 1\}$.
* `Papers.arxiv_2403_04704.antisymIsometry`: the isometric embedding
  $V : \mathbb{C}^{n+1} \to (\mathbb{C}^{n+1})^{\otimes n}$.
* `Papers.arxiv_2403_04704.embedFirstQudit`: the isometry
  $\ket{\varphi}_d \mapsto \ket{\varphi}_d \otimes \ket{0}_d^{\otimes (d - 2)}$ on
  `Fin (d - 1) → ZMod d`.

## Main results

* `Papers.arxiv_2403_04704.tensorPowMatrix_mulVec_leviCivita`:
  $U^{\otimes d} \varepsilon = (\det U)\,\varepsilon$.
* `Papers.arxiv_2403_04704.tensorPowMatrix_mul_antisymIsometry`:
  $U^{\otimes n} V = (\det U)\, V U^*$.
* `Papers.arxiv_2403_04704.exists_miyazaki_conj_unitary`: for any $d \ge 2$, there exists a
  fixed unitary $W \in U(d^{d - 1})$ such that for every $U \in U(d)$,
  $W^\dagger U^{\otimes (d - 1)} W (\mathbbm{1}_d \otimes \ket{0}^{\otimes(d-2)}) =
  (\det U) (U^* \otimes \ket{0}^{\otimes(d-2)})$.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset Equiv

/-! ### Tensor power matrices `U^{⊗ n}` -/

section TensorPow

/-- The $n$-fold tensor power $U^{\otimes n}$ acting on `Fin n → ι`. -/
def tensorPowMatrix (n : ℕ) {ι : Type*} (U : Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g ↦ ∏ r : Fin n, U (f r) (g r)

@[simp]
theorem tensorPowMatrix_apply (n : ℕ) {ι : Type*} (U : Matrix ι ι ℂ) (f g : Fin n → ι) :
    tensorPowMatrix n U f g = ∏ r : Fin n, U (f r) (g r) := by
  rfl

theorem tensorPowMatrix_one (n : ℕ) {ι : Type*} [DecidableEq ι] :
    tensorPowMatrix n (1 : Matrix ι ι ℂ) = 1 := by
  ext f g
  simp only [tensorPowMatrix_apply, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    have ⟨r, hr⟩ : ∃ r, f r ≠ g r := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

theorem tensorPowMatrix_mul (n : ℕ) {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℂ) :
    tensorPowMatrix n U * tensorPowMatrix n V = tensorPowMatrix n (U * V) := by
  ext f g
  simp only [Matrix.mul_apply, tensorPowMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun r x ↦ U (f r) x * V x (g r)).symm

theorem tensorPowMatrix_conjTranspose (n : ℕ) {ι : Type*} (U : Matrix ι ι ℂ) :
    (tensorPowMatrix n U)ᴴ = tensorPowMatrix n Uᴴ := by
  ext f g
  simp only [Matrix.conjTranspose_apply, tensorPowMatrix_apply, star_prod]

theorem tensorPowMatrix_mem_unitaryGroup (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    tensorPowMatrix n U ∈ unitaryGroup (Fin n → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPowMatrix_conjTranspose,
    tensorPowMatrix_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
    tensorPowMatrix_one]

end TensorPow

/-! ### Levi-Civita totally antisymmetric vector and `U^{⊗ d} ε = (det U) ε` -/

section LeviCivita

/-- The totally antisymmetric Levi-Civita amplitude vector on `Fin d → Fin d`:
`ε(f) = det(δ_{f r, c})`, which equals `sign(σ)` when `f = σ ∈ Perm(Fin d)` and `0` otherwise. -/
def leviCivita (d : ℕ) (f : Fin d → Fin d) : ℂ :=
  Matrix.det (Matrix.of fun r c : Fin d ↦ if f r = c then (1 : ℂ) else 0)

theorem leviCivita_eq_zero_of_not_injective {d : ℕ} {f : Fin d → Fin d}
    (hf : ¬Function.Injective f) : leviCivita d f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  unfold leviCivita
  refine Matrix.det_zero_of_row_eq hne ?_
  ext c
  simp [hij]

theorem leviCivita_perm {d : ℕ} (σ : Perm (Fin d)) :
    leviCivita d σ = (Perm.sign σ : ℂ) := by
  unfold leviCivita
  have hmat : (Matrix.of fun r c : Fin d ↦ if σ r = c then (1 : ℂ) else 0) =
      (1 : Matrix (Fin d) (Fin d) ℂ).submatrix σ id := by
    ext r c
    simp [Matrix.one_apply]
  rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]

theorem leviCivita_star {d : ℕ} (f : Fin d → Fin d) :
    star (leviCivita d f) = leviCivita d f := by
  by_cases hf : Function.Injective f
  · let σ : Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hσ : (σ : Fin d → Fin d) = f := rfl
    rw [← hσ, leviCivita_perm]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  · rw [leviCivita_eq_zero_of_not_injective hf, star_zero]

theorem det_submatrix_id_eq_det_mul_leviCivita {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → Fin d) :
    (U.submatrix f id).det = U.det * leviCivita d f := by
  by_cases hf : Function.Injective f
  · let σ : Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hσ : (σ : Fin d → Fin d) = f := rfl
    rw [← hσ, leviCivita_perm, Matrix.det_permute, mul_comm]
  · rw [leviCivita_eq_zero_of_not_injective hf, mul_zero]
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    refine Matrix.det_zero_of_row_eq hne ?_
    ext c
    simp [hij]

/-- **Antisymmetric eigenstate property**:
$U^{\otimes d} \varepsilon = (\det U)\,\varepsilon$ for every $d \times d$ complex matrix $U$. -/
theorem tensorPowMatrix_mulVec_leviCivita {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowMatrix d U *ᵥ leviCivita d = U.det • leviCivita d := by
  ext f
  simp only [Matrix.mulVec, dotProduct, tensorPowMatrix_apply, Pi.smul_apply, smul_eq_mul]
  rw [← det_submatrix_id_eq_det_mul_leviCivita, ← Matrix.det_transpose, Matrix.det_apply]
  have hbij :
      (∑ g : Fin d → Fin d, (∏ r : Fin d, U (f r) (g r)) * leviCivita d g) =
      ∑ σ : Perm (Fin d), (Perm.sign σ : ℤ) • ∏ r : Fin d, (U.submatrix f id)ᵀ (σ r) r := by
    classical
    let S : Finset (Fin d → Fin d) := Finset.univ.image (fun σ : Perm (Fin d) ↦ (σ : Fin d → Fin d))
    have hzero : ∀ g : Fin d → Fin d, g ∉ S →
        (∏ r : Fin d, U (f r) (g r)) * leviCivita d g = 0 := fun g hg ↦ by
      have hninj : ¬Function.Injective g := by
        intro hinj
        apply hg
        exact Finset.mem_image.mpr
          ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩
      rw [leviCivita_eq_zero_of_not_injective hninj, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun g _ hg ↦ hzero g hg]
    rw [Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ Equiv.coe_fn_injective h)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [leviCivita_perm, mul_comm, zsmul_eq_mul]
    rfl
  exact hbij

end LeviCivita

/-! ### Antisymmetric isometry `V : ℂ^{n+1} → (ℂ^{n+1})^{⊗ n}` -/

section AntisymIsometry

/-- The $(n+1)$-column isometry `V : ℂ^{n+1} → (ℂ^{n+1})^{⊗ n}` with entries
`V(x, j) = (1 / √(n!)) * ε(j, x_0, ..., x_{n-1})`. -/
noncomputable def antisymIsometry (n : ℕ) : Matrix (Fin n → Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun x j ↦
    (((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) * leviCivita (n + 1) (Fin.cons j x)

@[simp]
theorem antisymIsometry_apply (n : ℕ) (x : Fin n → Fin (n + 1)) (j : Fin (n + 1)) :
    antisymIsometry n x j =
      (((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) * leviCivita (n + 1) (Fin.cons j x) := by
  rfl

private theorem leviCivita_cons_mul_eq_zero_of_ne {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k)
    (x : Fin n → Fin (n + 1)) :
    leviCivita (n + 1) (Fin.cons j x) * leviCivita (n + 1) (Fin.cons k x) = 0 := by
  by_cases hj : Function.Injective (Fin.cons j x)
  · have hsurj : Function.Surjective (Fin.cons j x) :=
      (Finite.injective_iff_bijective.mp hj).2
    obtain ⟨r, hr⟩ := hsurj k
    cases r using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hr
      exact absurd hr hjk
    | succ i =>
      simp only [Fin.cons_succ] at hr
      have hkninj : ¬Function.Injective (Fin.cons k x) := by
        intro hk
        have h0i : (0 : Fin (n + 1)) = i.succ := hk (by simp [hr])
        exact Fin.succ_ne_zero i h0i.symm
      rw [leviCivita_eq_zero_of_not_injective hkninj, mul_zero]
  · rw [leviCivita_eq_zero_of_not_injective hj, zero_mul]

private theorem sum_leviCivita_cons_sq (n : ℕ) (j : Fin (n + 1)) :
    (∑ x : Fin n → Fin (n + 1),
      leviCivita (n + 1) (Fin.cons j x) * leviCivita (n + 1) (Fin.cons j x)) =
      (Nat.factorial n : ℂ) := by
  classical
  let embed : Perm (Fin n) → (Fin n → Fin (n + 1)) := fun σ r ↦ j.succAbove (σ r)
  have hembed_inj : Function.Injective embed := fun σ₁ σ₂ h ↦
    Equiv.ext fun r ↦ Fin.succAbove_right_injective (congr_fun h r)
  have hcons_inj : ∀ σ : Perm (Fin n), Function.Injective (Fin.cons j (embed σ)) := by
    intro σ a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Fin.cons_zero, Fin.cons_succ, embed] at hab
        exact absurd hab.symm (Fin.succAbove_ne j (σ i))
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ, embed] at hab
        exact absurd hab (Fin.succAbove_ne j (σ i))
      | succ l =>
        simp only [Fin.cons_succ, embed] at hab
        exact congr_arg Fin.succ (σ.injective (Fin.succAbove_right_injective hab))
  let S : Finset (Fin n → Fin (n + 1)) := Finset.univ.image embed
  have hzero : ∀ x : Fin n → Fin (n + 1), x ∉ S →
      leviCivita (n + 1) (Fin.cons j x) * leviCivita (n + 1) (Fin.cons j x) = 0 := fun x hx ↦ by
    have hninj : ¬Function.Injective (Fin.cons j x) := by
      intro hinj
      apply hx
      -- Construct σ : Perm (Fin n) with embed σ = x
      have hx_ne : ∀ r : Fin n, x r ≠ j := fun r hxj ↦
        Fin.succ_ne_zero r (hinj (by simp [hxj]))
      have hx_inj : Function.Injective x := fun r₁ r₂ h ↦
        Fin.succ_injective _ (hinj (by simp [h]))
      have hpred : ∀ r : Fin n, ∃ y : Fin n, j.succAbove y = x r := fun r ↦
        Fin.exists_succAbove_eq (hx_ne r)
      choose g hg using hpred
      have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
        hx_inj (by rw [← hg r₁, ← hg r₂, h])
      let σ : Perm (Fin n) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, funext fun r ↦ hg r⟩
    rw [leviCivita_eq_zero_of_not_injective hninj, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hzero x hx]
  rw [Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ hembed_inj h)]
  have hterm : ∀ σ : Perm (Fin n),
      leviCivita (n + 1) (Fin.cons j (embed σ)) *
        leviCivita (n + 1) (Fin.cons j (embed σ)) = 1 := by
    intro σ
    let τ : Perm (Fin (n + 1)) :=
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hcons_inj σ))
    have hτ : (τ : Fin (n + 1) → Fin (n + 1)) = Fin.cons j (embed σ) := rfl
    rw [← hτ, leviCivita_perm]
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The columns of `antisymIsometry n` are orthonormal: `V† V = 1`. -/
theorem antisymIsometry_conjTranspose_mul_self (n : ℕ) :
    (antisymIsometry n)ᴴ * antisymIsometry n = 1 := by
  ext j k
  have hfact_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : Fin n → Fin (n + 1),
      (antisymIsometry n)ᴴ j x * antisymIsometry n x k =
      ((Nat.factorial n : ℂ)⁻¹) *
        (leviCivita (n + 1) (Fin.cons j x) * leviCivita (n + 1) (Fin.cons k x)) := fun x ↦ by
    simp only [Matrix.conjTranspose_apply, antisymIsometry_apply, star_mul', leviCivita_star,
      Complex.star_def, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sum_leviCivita_cons_sq,
      inv_mul_cancel₀ hfact_ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
      Finset.sum_eq_zero fun x _ ↦ leviCivita_cons_mul_eq_zero_of_ne hjk x, mul_zero]

/-- **Core Miyazaki identity**:
For any unitary $U \in U(n + 1)$,
$$U^{\otimes n} \cdot V = (\det U) \cdot V \cdot U^*.$$ -/
theorem tensorPowMatrix_mul_antisymIsometry (n : ℕ)
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hU : U ∈ unitaryGroup (Fin (n + 1)) ℂ) :
    tensorPowMatrix n U * antisymIsometry n =
      U.det • (antisymIsometry n * U.map star) := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  -- First establish: U.det * V x a = ∑ b, U a b * (U^{⊗ n} * V) x b
  have heig : ∀ (a : Fin (n + 1)) (x : Fin n → Fin (n + 1)),
      U.det * antisymIsometry n x a =
      ∑ b : Fin (n + 1), U a b * (tensorPowMatrix n U * antisymIsometry n) x b := by
    intro a x
    have hrow := congr_fun (tensorPowMatrix_mulVec_leviCivita U) (Fin.cons a x)
    simp only [Matrix.mulVec, dotProduct, tensorPowMatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
    -- Split sum over g : Fin (n + 1) → Fin (n + 1) into b = g 0 and y = Fin.tail g
    let e : (Fin (n + 1) → Fin (n + 1)) ≃ Fin (n + 1) × (Fin n → Fin (n + 1)) :=
      { toFun := fun g ↦ (g 0, Fin.tail g)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun g ↦ Fin.cons_self_tail g
        right_inv := fun ⟨b, y⟩ ↦ by simp }
    have hsplit :
        (∑ g : Fin (n + 1) → Fin (n + 1),
          (∏ r : Fin (n + 1), U (Fin.cons (α := fun _ ↦ Fin (n + 1)) a x r) (g r)) *
            leviCivita (n + 1) g) =
        ∑ b : Fin (n + 1), U a b *
          ∑ y : Fin n → Fin (n + 1),
            (∏ r : Fin n, U (x r) (y r)) * leviCivita (n + 1) (Fin.cons b y) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change (∏ r : Fin (n + 1),
          U (Fin.cons (α := fun _ ↦ Fin (n + 1)) a x r)
            (Fin.cons (α := fun _ ↦ Fin (n + 1)) b y r)) *
          leviCivita (n + 1) (Fin.cons b y) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hsplit] at hrow
    have hscale := congr_arg (fun z : ℂ ↦ (((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) * z) hrow
    simp only [antisymIsometry_apply, Matrix.mul_apply, tensorPowMatrix_apply] at hscale ⊢
    calc
      U.det * ((((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) * leviCivita (n + 1) (Fin.cons a x))
          = (((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) *
              (U.det * leviCivita (n + 1) (Fin.cons a x)) := by ring
      _ = (((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) *
            ∑ b : Fin (n + 1), U a b *
              ∑ y : Fin n → Fin (n + 1),
                (∏ r : Fin n, U (x r) (y r)) * leviCivita (n + 1) (Fin.cons b y) := hscale.symm
      _ = ∑ b : Fin (n + 1), U a b *
            ∑ y : Fin n → Fin (n + 1),
              (∏ r : Fin n, U (x r) (y r)) *
                ((((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) *
                  leviCivita (n + 1) (Fin.cons b y)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← mul_assoc, mul_comm (((Real.sqrt (Nat.factorial n))⁻¹ : ℝ) : ℂ) (U a b),
              mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ by ring
  -- Now multiply heig by Uᴴ k a and sum over a
  ext x k
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul]
  have hsum :
      ∑ a : Fin (n + 1), Uᴴ k a * (U.det * antisymIsometry n x a) =
      ∑ a : Fin (n + 1), Uᴴ k a *
        ∑ b : Fin (n + 1), U a b * (tensorPowMatrix n U * antisymIsometry n) x b :=
    Finset.sum_congr rfl fun a _ ↦ congr_arg (Uᴴ k a * ·) (heig a x)
  have hlhs :
      (∑ a : Fin (n + 1), Uᴴ k a * (U.det * antisymIsometry n x a)) =
      U.det * ∑ a : Fin (n + 1), antisymIsometry n x a * star (U a k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    ring
  have hrhs :
      (∑ a : Fin (n + 1), Uᴴ k a *
        ∑ b : Fin (n + 1), U a b * (tensorPowMatrix n U * antisymIsometry n) x b) =
      (tensorPowMatrix n U * antisymIsometry n) x k := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin (n + 1),
        (∑ a : Fin (n + 1), Uᴴ k a * U a b * (tensorPowMatrix n U * antisymIsometry n) x b) =
        if k = b then (tensorPowMatrix n U * antisymIsometry n) x k else 0 := fun b ↦ by
      rw [← Finset.sum_mul]
      have hkb : (∑ a : Fin (n + 1), Uᴴ k a * U a b) = if k = b then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU k) b
      rw [hkb]
      by_cases h : k = b
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun b _ ↦ hinner b]
    simp
  rw [hlhs, hrhs] at hsum
  exact hsum.symm

end AntisymIsometry

/-! ### Unitary extension on `Fin (d - 1) → ZMod d` (Miyazaki parallel conjugation circuit) -/

section MiyazakiCircuit

/-- The computational basis state `|j⟩_d ⊗ |0⟩_d^{⊗(d - 2)}` on `Fin (d - 1) → ZMod d`,
placing `j` on wire `0` and `0` on wires `1, ..., d - 2`. -/
def initAncWire {d : ℕ} (j : ZMod d) : Fin (d - 1) → ZMod d :=
  fun r ↦ if r.val = 0 then j else 0

@[simp]
theorem initAncWire_apply {d : ℕ} (j : ZMod d) (r : Fin (d - 1)) :
    initAncWire j r = if r.val = 0 then j else 0 := by
  rfl

/-- Isometric embedding `ℂ^d → (ℂ^d)^{⊗(d-1)}` mapping `|j⟩ ↦ |j⟩ ⊗ |0⟩^{⊗(d-2)}`. -/
def embedFirstQudit (d : ℕ) : Matrix (Fin (d - 1) → ZMod d) (ZMod d) ℂ :=
  Matrix.of fun f j ↦ if f = initAncWire j then 1 else 0

@[simp]
theorem embedFirstQudit_apply (d : ℕ) (f : Fin (d - 1) → ZMod d) (j : ZMod d) :
    embedFirstQudit d f j = if f = initAncWire j then 1 else 0 := by
  rfl

theorem initAncWire_injective {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (initAncWire (d := d)) := fun j₁ j₂ h ↦ by
  have h0 := congr_fun h ⟨0, by omega⟩
  simpa [initAncWire] using h0

theorem embedFirstQudit_conjTranspose_mul_self {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (embedFirstQudit d)ᴴ * embedFirstQudit d = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (initAncWire k)]
  · simp only [Matrix.conjTranspose_apply, embedFirstQudit_apply, ↓reduceIte, mul_one]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : initAncWire k ≠ initAncWire j :=
        fun h ↦ hjk (initAncWire_injective hd h.symm)
      simp [hjk, hne]
  · intro f _ hf
    simp [embedFirstQudit_apply, hf]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Miyazaki et al. (2019) Parallel Complex Conjugation Circuit**:
For every dimension $d \ge 2$, there exists a fixed ($U$-independent) unitary
$W \in U(d^{d - 1})$ on `Fin (d - 1) → ZMod d` such that for **every** $d$-dimensional unitary
$U \in U(d)$,
$$W^\dagger \cdot U^{\otimes (d - 1)} \cdot W \cdot (\mathbbm{1}_d \otimes \ket{0}^{\otimes(d-2)})
= (\det U) \cdot (\mathbbm{1}_d \otimes \ket{0}^{\otimes(d-2)}) \cdot U^*.$$
In particular, for every $U \in SU(d)$ ($\det U = 1$), $W^\dagger U^{\otimes(d-1)} W$ implements
$U^*$ exactly on $\ket{\varphi}_d \otimes \ket{0}_d^{\otimes(d-2)}$. -/
theorem exists_miyazaki_conj_unitary {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ,
      ∀ {U : Matrix (ZMod d) (ZMod d) ℂ}, U ∈ unitaryGroup (ZMod d) ℂ →
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
          tensorPowMatrix (d - 1) U *
          (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
          embedFirstQudit d =
        U.det • (embedFirstQudit d * U.map star) := by
  classical
  -- Write d = n + 1 so ZMod d ≃ Fin (n + 1)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  subst hn
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  -- Canonical equivalence e : ZMod (n + 1) ≃ Fin (n + 1) (definitional!)
  let e : ZMod (n + 1) ≃ Fin (n + 1) := ZMod.finEquiv (n + 1) |>.toEquiv
  let ePow : (Fin n → ZMod (n + 1)) ≃ (Fin n → Fin (n + 1)) := Equiv.arrowCongr (Equiv.refl _) e
  -- Transfer antisymIsometry n to ZMod (n + 1)
  let V : Matrix (Fin n → ZMod (n + 1)) (ZMod (n + 1)) ℂ :=
    (antisymIsometry n).submatrix ePow e
  have hV_iso : Vᴴ * V = 1 := by
    ext j k
    have h1 := congr_fun (congr_fun (antisymIsometry_conjTranspose_mul_self n) (e j)) (e k)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
    calc
      ∑ x : Fin n → ZMod (n + 1), Vᴴ j x * V x k
          = ∑ y : Fin n → Fin (n + 1),
              (antisymIsometry n)ᴴ (e j) y * antisymIsometry n y (e k) := by
            refine Fintype.sum_equiv ePow _ _ fun x ↦ ?_
            simp [V, Matrix.conjTranspose_apply]
      _ = if e j = e k then 1 else 0 := h1
      _ = if j = k then 1 else 0 := by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, e.injective.ne hjk]
  have hV_conj : ∀ {U : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℂ},
      U ∈ unitaryGroup (ZMod (n + 1)) ℂ →
      tensorPowMatrix n U * V = U.det • (V * U.map star) := by
    intro U hU
    let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.submatrix e.symm e.symm
    have hU' : U' ∈ unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
      ext i j
      have h1 := congr_fun (congr_fun hU (e.symm i)) (e.symm j)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
      calc
        ∑ k : Fin (n + 1), U' i k * star U' k j
            = ∑ a : ZMod (n + 1), U (e.symm i) a * star U a (e.symm j) := by
              refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
              simp [U', Matrix.star_apply]
        _ = if e.symm i = e.symm j then 1 else 0 := h1
        _ = if i = j then 1 else 0 := by
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij, e.symm.injective.ne hij]
    have hdet : U'.det = U.det := Matrix.det_submatrix_equiv_self e.symm U
    have hmain := tensorPowMatrix_mul_antisymIsometry n hU'
    ext x k
    have hxk := congr_fun (congr_fun hmain (ePow x)) (e k)
    rw [hdet] at hxk
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, tensorPowMatrix_apply,
      Matrix.map_apply] at hxk ⊢
    calc
      ∑ y : Fin n → ZMod (n + 1), (∏ r : Fin n, U (x r) (y r)) * V y k
          = ∑ y' : Fin n → Fin (n + 1),
              (∏ r : Fin n, U' (ePow x r) (y' r)) * antisymIsometry n y' (e k) := by
            refine Fintype.sum_equiv ePow _ _ fun y ↦ ?_
            simp [U', ePow, V]
      _ = U.det * ∑ a' : Fin (n + 1), antisymIsometry n (ePow x) a' * star (U' a' (e k)) := hxk
      _ = U.det * ∑ a : ZMod (n + 1), V x a * star (U a k) :=
            congr_arg (U.det * ·) (Fintype.sum_equiv e _ _ fun a ↦ by simp [V, U']).symm
  -- Build orthonormal basis extending the columns of V on s = range (initAncWire)
  let s : Set (Fin n → ZMod (n + 1)) := Set.range (initAncWire (d := n + 1))
  let vcol : (Fin n → ZMod (n + 1)) → EuclideanSpace ℂ (Fin n → ZMod (n + 1)) :=
    fun f ↦ WithLp.toLp 2 (fun x ↦ V x (f ⟨0, by omega⟩))
  have hv_ortho : Orthonormal ℂ (s.domRestrict vcol) := by
    rw [orthonormal_iff_ite]
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    obtain ⟨j₁, rfl⟩ := hf₁
    obtain ⟨j₂, rfl⟩ := hf₂
    have h01 : initAncWire (d := n + 1) j₁ ⟨0, by omega⟩ = j₁ := by simp [initAncWire]
    have h02 : initAncWire (d := n + 1) j₂ ⟨0, by omega⟩ = j₂ := by simp [initAncWire]
    rw [Set.domRestrict_apply, Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot :
        (vcol (initAncWire j₂)).ofLp ⬝ᵥ star (vcol (initAncWire j₁)).ofLp =
        (Vᴴ * V) j₁ j₂ := by
      simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, vcol,
        h01, h02, mul_comm]
    change (vcol (initAncWire j₂)).ofLp ⬝ᵥ star (vcol (initAncWire j₁)).ofLp = _
    rw [hdot, hV_iso, Matrix.one_apply]
    by_cases hjk : j₁ = j₂
    · subst hjk; simp
    · have hne : (⟨initAncWire j₁, ⟨j₁, rfl⟩⟩ : s) ≠ ⟨initAncWire j₂, ⟨j₂, rfl⟩⟩ := fun h ↦
        hjk (initAncWire_injective hd (congr_arg Subtype.val h))
      simp [hjk, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod (n + 1))) =
      Fintype.card (Fin n → ZMod (n + 1)) := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  -- Form the unitary matrix W whose columns are b f
  let Wmat : Matrix (Fin n → ZMod (n + 1)) (Fin n → ZMod (n + 1)) ℂ :=
    Matrix.of fun x f ↦ (b f).ofLp x
  have hW_mem : Wmat ∈ unitaryGroup (Fin n → ZMod (n + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    simp [Wmat]
  let Emat : Matrix (Fin n → ZMod (n + 1)) (ZMod (n + 1)) ℂ :=
    fun f j ↦ embedFirstQudit (n + 1) f j
  have hW_embed : Wmat * Emat = V := by
    ext x j
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single (initAncWire j) ?_ ?_).trans ?_
    · intro f _ hf
      change Wmat x f * embedFirstQudit (n + 1) f j = 0
      rw [embedFirstQudit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hf), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · change Wmat x (initAncWire j) * embedFirstQudit (n + 1) (initAncWire j) j = V x j
      rw [embedFirstQudit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      have hmem : initAncWire (d := n + 1) j ∈ s := ⟨j, rfl⟩
      have hbf := hb (initAncWire j) hmem
      have h0j : initAncWire (d := n + 1) j ⟨0, by omega⟩ = j := by simp [initAncWire]
      simpa [Wmat, vcol, h0j] using congr_fun (congr_arg WithLp.ofLp hbf) x
  refine ⟨⟨Wmat, hW_mem⟩, fun {U} hU ↦ ?_⟩
  have hWW : Wmatᴴ * Wmat = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hmain : Wmatᴴ * tensorPowMatrix n U * Wmat * Emat = U.det • (Emat * U.map star) := by
    calc
      Wmatᴴ * tensorPowMatrix n U * Wmat * Emat
          = Wmatᴴ * (tensorPowMatrix n U * (Wmat * Emat)) := by
            simp only [Matrix.mul_assoc]
      _ = Wmatᴴ * (tensorPowMatrix n U * V) := by rw [hW_embed]
      _ = Wmatᴴ * (U.det • (V * U.map star)) := by rw [hV_conj hU]
      _ = U.det • ((Wmatᴴ * V) * U.map star) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = U.det • ((Wmatᴴ * (Wmat * Emat)) * U.map star) := by rw [hW_embed]
      _ = U.det • (((Wmatᴴ * Wmat) * Emat) * U.map star) := by simp only [Matrix.mul_assoc]
      _ = U.det • (Emat * U.map star) := by rw [hWW, Matrix.one_mul]
  exact hmain

/-- Exact $SU(d)$ specialization of Miyazaki's parallel complex conjugation circuit
(`main.tex:637, 800`): for $U \in SU(d)$, $\det U = 1$ so the global phase vanishes. -/
theorem exists_miyazaki_conj_unitary_specialUnitary {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ,
      ∀ {U : Matrix (ZMod d) (ZMod d) ℂ}, U ∈ Matrix.specialUnitaryGroup (ZMod d) ℂ →
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
          tensorPowMatrix (d - 1) U *
          (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
          embedFirstQudit d =
        embedFirstQudit d * U.map star := by
  obtain ⟨W, hW⟩ := exists_miyazaki_conj_unitary (d := d) hd
  refine ⟨W, fun {U} hU ↦ ?_⟩
  have hdet : U.det = 1 := hU.2
  rw [hW hU.1, hdet, one_smul]

end MiyazakiCircuit

end Papers.arxiv_2403_04704
