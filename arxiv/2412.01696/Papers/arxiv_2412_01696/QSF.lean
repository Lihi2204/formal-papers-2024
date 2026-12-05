module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2412_01696.Defs
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantum State Function (QSF) Framework (Section 2.1)

Formalizes Section 2.1 of Yao, Liu, Lin, and Wang (`arXiv:2412.01696`):

* Cyclic-permutation trace identities (`trace_cyclicPermMatrix_mul_tensorProd`,
  `trace_cyclicPermMatrix_mul_tensorPower`, `trace_tensorPower_mul_cyclicPermMatrix_conjTranspose`).
* Unitarity of every QSF circuit component and the exact product identity
  $\prod_{k=1}^n C^k\text{-}U_k = \bigoplus_{k=1}^n U_k$ (`main.tex:548`).
* Exact output state (Eq. (2), `main.tex:552`) and Pauli-$X$ expectation value (Eq. (3),
  `main.tex:557`).
* **Theorem 1** (`\label{thm:polynomial_transform_general}`, `main.tex:536-538`, Algorithm 1):
  Hoeffding estimation guarantee with explicit $\gamma = \sum_{j=1}^n |\alpha_j|$ and failure
  probability $\delta \in (0, 1)$, plus the $\mathcal{O}(n/\varepsilon^2)$ copy bound for
  uniformly bounded $\gamma$.
* **Remark 1** (`main.tex:568-569`): joint expectation value $\langle X_{A'} \otimes M_{B_1}
  \rangle = \frac{1}{\gamma} \mathrm{Tr}(M F_n(\rho))$ for the matrix polynomial
  $F_n(\rho) = \sum_{j=1}^n \alpha_j \rho^j$.
* Post-measurement state formula (Eq. (4), `main.tex:576-579`) and exact input-state recycling
  of the untouched last $n - j$ copies (`main.tex:580`, Algorithm 1 Step 4).
-/

public section

namespace Papers.arxiv_2412_01696

open Matrix Finset
open scoped Kronecker ComplexOrder

private def splitFinEquiv (n k : ℕ) (hkn : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n - k) where
  toFun i := if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - k, by omega⟩
  invFun s := match s with
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨k + i.1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases hi : i.1 < k
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      omega
  right_inv s := by
    rcases s with i | i
    · simp [i.2]
    · simp only [show ¬ (k + i.1 < k) by omega, ↓reduceDIte, add_tsub_cancel_left]

private def splitFunEquiv (ι : Type*) (n k : ℕ) (hkn : k ≤ n) :
    (Fin n → ι) ≃ (Fin k → ι) × (Fin (n - k) → ι) :=
  (Equiv.arrowCongr (splitFinEquiv n k hkn) (Equiv.refl ι)).trans
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) ι)

private theorem splitFunEquiv_symm_inl {ι : Type*} (n k : ℕ) (hkn : k ≤ n)
    (f₁ : Fin k → ι) (f₂ : Fin (n - k) → ι) (j : Fin k) :
    (splitFunEquiv ι n k hkn).symm (f₁, f₂) ((splitFinEquiv n k hkn).symm (Sum.inl j)) = f₁ j := by
  simp [splitFunEquiv]

private theorem splitFunEquiv_symm_inr {ι : Type*} (n k : ℕ) (hkn : k ≤ n)
    (f₁ : Fin k → ι) (f₂ : Fin (n - k) → ι) (j : Fin (n - k)) :
    (splitFunEquiv ι n k hkn).symm (f₁, f₂) ((splitFinEquiv n k hkn).symm (Sum.inr j)) = f₂ j := by
  simp [splitFunEquiv]

private theorem kronecker_conjTranspose_eq {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

private theorem kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hB : B ∈ Matrix.unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (α × β) ℂ := by
  have hA' := Matrix.mem_unitaryGroup_iff.mp hA
  have hB' := Matrix.mem_unitaryGroup_iff.mp hB
  rw [Matrix.star_eq_conjTranspose] at hA' hB'
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronecker_conjTranspose_eq,
    ← Matrix.mul_kronecker_mul, hA', hB', Matrix.one_kronecker_one]

section CyclicTraceTrick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered matrix product $\rho_0 \rho_1 \cdots \rho_{k-1}$ of the first `k` matrices in `ρs`. -/
noncomputable def orderedProd {n : ℕ} (k : ℕ) (hkn : k ≤ n) (ρs : Fin n → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  match k with
  | 0 => 1
  | m + 1 => orderedProd m (by omega) ρs * ρs ⟨m, hkn⟩

theorem orderedProd_zero {n : ℕ} (ρs : Fin n → Matrix ι ι ℂ) :
    orderedProd 0 (Nat.zero_le n) ρs = 1 := by
  rfl

theorem orderedProd_succ {n m : ℕ} (hm : m + 1 ≤ n) (ρs : Fin n → Matrix ι ι ℂ) :
    orderedProd (m + 1) hm ρs = orderedProd m (by omega) ρs * ρs ⟨m, hm⟩ := by
  rfl

theorem orderedProd_const {n : ℕ} (k : ℕ) (hkn : k ≤ n) (ρ : Matrix ι ι ℂ) :
    orderedProd k hkn (fun _ : Fin n ↦ ρ) = ρ ^ k := by
  induction k with
  | zero => simp [orderedProd_zero]
  | succ m ih =>
    rw [orderedProd_succ, ih (by omega), pow_succ]

private theorem sum_chain_eq_orderedProd_succ {n : ℕ} (m : ℕ) (hmn : m + 1 ≤ n)
    (ρs : Fin n → Matrix ι ι ℂ) (a b : ι) :
    ∑ g : Fin m → ι,
      (∏ j : Fin m,
        ρs ⟨j.1, by omega⟩ (if j.1 = 0 then a else g ⟨j.1 - 1, by omega⟩) (g j)) *
        ρs ⟨m, hmn⟩ (if hm : m = 0 then a else g ⟨m - 1, by omega⟩) b =
      orderedProd (m + 1) hmn ρs a b := by
  induction m generalizing b with
  | zero =>
    rw [orderedProd_succ, orderedProd_zero, Matrix.one_mul]
    simp only [↓reduceDIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_smul]
  | succ r ih =>
    let heq_split : (Fin (r + 1) → ι) ≃ (Fin r → ι) × ι :=
      { toFun := fun g ↦ (fun j ↦ g ⟨j.1, by omega⟩, g ⟨r, by omega⟩)
        invFun := fun p j ↦ if hj : j.1 < r then p.1 ⟨j.1, hj⟩ else p.2
        left_inv := fun g ↦ by
          ext j
          dsimp only
          by_cases hj : j.1 < r
          · simp only [hj, ↓reduceDIte]
          · simp only [hj, ↓reduceDIte]
            congr 1; ext; dsimp only; have := j.2; omega
        right_inv := fun p ↦ by
          rcases p with ⟨g', x⟩
          ext j
          · simp only [show j.1 < r from j.2, ↓reduceDIte]
          · simp only [show ¬ (r < r) from Nat.lt_irrefl r, ↓reduceDIte] }
    rw [← Equiv.sum_comp heq_split.symm, Fintype.sum_prod_type_right]
    rw [orderedProd_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ih (by omega) x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    have hlast :
        (if h : r + 1 = 0 then a else heq_split.symm (g', x) ⟨r + 1 - 1, by omega⟩) = x := by
      simp [heq_split]
    rw [hlast]
    congr 1
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have harg2 : heq_split.symm (g', x) j.castSucc = g' j := by
        simp [heq_split, j.2]
      have harg1 :
          (if j.castSucc.1 = 0 then a
            else heq_split.symm (g', x) ⟨j.castSucc.1 - 1, by omega⟩) =
          (if j.1 = 0 then a else g' ⟨j.1 - 1, by omega⟩) := by
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · have hlt : j.1 - 1 < r := by omega
          simp [heq_split, hj0, hlt]
      rw [harg1, harg2]
      rfl
    · have harg2 : heq_split.symm (g', x) (Fin.last r) = x := by
        simp [heq_split]
      have harg1 :
          (if (Fin.last r).1 = 0 then a
            else heq_split.symm (g', x) ⟨(Fin.last r).1 - 1, by simp⟩) =
          (if hr : r = 0 then a else g' ⟨r - 1, by omega⟩) := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hlt : r - 1 < r := by omega
          simp [heq_split, hr0, hlt]
      rw [harg1, harg2]
      rfl

/-- Master cyclic-permutation trace identity (`main.tex:557`, `710`): for `1 ≤ k ≤ n`, if the
trailing `n - k` matrices have trace `1`, then
$\mathrm{Tr}(P_k (\bigotimes_{i=0}^{n-1} \rho_i)) = \mathrm{Tr}(\rho_0 \rho_1 \cdots \rho_{k-1})$.
-/
theorem trace_cyclicPermMatrix_mul_tensorProd {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ρs : Fin n → Matrix ι ι ℂ) (hrest : ∀ i : Fin n, k ≤ i.1 → (ρs i).trace = 1) :
    (cyclicPermMatrix n k ι * tensorProd ρs).trace = (orderedProd k hkn ρs).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Matrix.trace, Matrix.diag, cyclicPermMatrix_mul_apply, tensorProd_apply]
  rw [← Equiv.sum_comp (splitFunEquiv ι n (m + 1) hkn).symm, Fintype.sum_prod_type]
  have hterm : ∀ (f₁ : Fin (m + 1) → ι) (f₂ : Fin (n - (m + 1)) → ι),
      ∏ i : Fin n,
        ρs i (((splitFunEquiv ι n (m + 1) hkn).symm (f₁, f₂) ∘ cyclicPerm n (m + 1)) i)
          ((splitFunEquiv ι n (m + 1) hkn).symm (f₁, f₂) i) =
      (∏ j : Fin (m + 1),
        ρs ⟨j.1, by omega⟩
          (if hj : j.1 = 0 then f₁ ⟨m, by omega⟩ else f₁ ⟨j.1 - 1, by omega⟩) (f₁ j)) *
      (∏ j : Fin (n - (m + 1)), ρs ⟨m + 1 + j.1, by omega⟩ (f₂ j) (f₂ j)) := by
    intro f₁ f₂
    rw [← Equiv.prod_comp (splitFinEquiv n (m + 1) hkn).symm, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have harg2 := splitFunEquiv_symm_inl n (m + 1) hkn f₁ f₂ j
      have harg1 :
          (splitFunEquiv ι n (m + 1) hkn).symm (f₁, f₂)
            (cyclicPerm n (m + 1) ((splitFinEquiv n (m + 1) hkn).symm (Sum.inl j))) =
          if hj : j.1 = 0 then f₁ ⟨m, by omega⟩ else f₁ ⟨j.1 - 1, by omega⟩ := by
        by_cases hj0 : j.1 = 0
        · rw [dite_eq_left hj0]
          have hjeq : (splitFinEquiv n (m + 1) hkn).symm (Sum.inl j) = ⟨0, by omega⟩ :=
            Fin.ext (by simpa [splitFinEquiv] using hj0)
          rw [hjeq]
          have hcp : cyclicPerm n (m + 1) ⟨0, by omega⟩ =
              (splitFinEquiv n (m + 1) hkn).symm (Sum.inl ⟨m, by omega⟩) :=
            Fin.ext (by simpa [splitFinEquiv] using cyclicPerm_apply_zero hk1 hkn)
          rw [hcp, splitFunEquiv_symm_inl]
        · rw [dite_eq_right hj0]
          have hj1 : j.1 = (j.1 - 1) + 1 := by omega
          have hjeq : (splitFinEquiv n (m + 1) hkn).symm (Sum.inl j) = ⟨(j.1 - 1) + 1, by omega⟩ :=
            Fin.ext (by simpa [splitFinEquiv] using hj1)
          rw [hjeq]
          have hcp : cyclicPerm n (m + 1) ⟨(j.1 - 1) + 1, by omega⟩ =
              (splitFinEquiv n (m + 1) hkn).symm (Sum.inl ⟨j.1 - 1, by omega⟩) :=
            Fin.ext (by simpa [splitFinEquiv] using cyclicPerm_apply_succ (j.1 - 1) (by omega) hkn)
          rw [hcp, splitFunEquiv_symm_inl]
      simp only [Function.comp_apply, harg1, harg2]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hfix : cyclicPerm n (m + 1) ((splitFinEquiv n (m + 1) hkn).symm (Sum.inr j)) =
          (splitFinEquiv n (m + 1) hkn).symm (Sum.inr j) :=
        cyclicPerm_apply_of_ge _ (by simp [splitFinEquiv])
      have hval := splitFunEquiv_symm_inr n (m + 1) hkn f₁ f₂ j
      simp only [Function.comp_apply, hfix, hval]
      rfl
  simp_rw [hterm, ← Finset.mul_sum]
  have htail : ∑ f₂ : Fin (n - (m + 1)) → ι, ∏ j : Fin (n - (m + 1)),
      ρs ⟨m + 1 + j.1, by omega⟩ (f₂ j) (f₂ j) = 1 := by
    rw [(Fintype.prod_sum fun (j : Fin (n - (m + 1))) (x : ι) ↦
      ρs ⟨m + 1 + j.1, by omega⟩ x x).symm]
    exact Finset.prod_eq_one fun j _ ↦ hrest ⟨m + 1 + j.1, by omega⟩ (Nat.le_add_right (m + 1) j.1)
  simp_rw [htail, mul_one]
  let hsplitk : (Fin (m + 1) → ι) ≃ (Fin m → ι) × ι :=
    { toFun := fun f₁ ↦ (fun j ↦ f₁ ⟨j.1, by omega⟩, f₁ ⟨m, by omega⟩)
      invFun := fun p j ↦ if hj : j.1 < m then p.1 ⟨j.1, hj⟩ else p.2
      left_inv := fun f₁ ↦ by
        ext j; dsimp only
        by_cases hj : j.1 < m
        · simp [hj]
        · simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp only; have := j.2; omega
      right_inv := fun p ↦ by
        rcases p with ⟨g, a⟩
        ext j
        · simp [j.2]
        · simp }
  rw [← Equiv.sum_comp hsplitk.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sum_chain_eq_orderedProd_succ m hkn ρs a a]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h2 : hsplitk.symm (g, a) j.castSucc = g j := by simp [hsplitk, j.2]
    have h1 :
        (if hj : j.castSucc.1 = 0 then hsplitk.symm (g, a) ⟨m, by omega⟩
          else hsplitk.symm (g, a) ⟨j.castSucc.1 - 1, by omega⟩) =
        (if hj : j.1 = 0 then a else g ⟨j.1 - 1, by omega⟩) := by
      by_cases hj0 : j.1 = 0
      · simp [hsplitk, hj0]
      · have hlt : j.1 - 1 < m := by omega
        simp [hsplitk, hj0, hlt]
    rw [h1, h2]
    rfl
  · have h2 : hsplitk.symm (g, a) (Fin.last m) = a := by simp [hsplitk]
    have h1 :
        (if hj : (Fin.last m).1 = 0 then hsplitk.symm (g, a) ⟨m, by omega⟩
          else hsplitk.symm (g, a) ⟨(Fin.last m).1 - 1, by omega⟩) =
        (if hm : m = 0 then a else g ⟨m - 1, by omega⟩) := by
      by_cases hm0 : m = 0
      · simp [hsplitk, hm0]
      · have hlt : m - 1 < m := by omega
        simp [hsplitk, hm0, hlt]
    rw [h1, h2]
    rfl

/-- Adjoint cyclic-permutation trace identity via transposition:
$\mathrm{Tr}((\bigotimes_i \rho_i) P_k^\dagger) = \mathrm{Tr}(\rho_0^\top \cdots \rho_{k-1}^\top)$.
-/
theorem trace_tensorProd_mul_cyclicPermMatrix_conjTranspose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ρs : Fin n → Matrix ι ι ℂ) (hrest : ∀ i : Fin n, k ≤ i.1 → (ρs i).trace = 1) :
    (tensorProd ρs * (cyclicPermMatrix n k ι)ᴴ).trace =
      (orderedProd k hkn (fun i ↦ (ρs i)ᵀ)).trace := by
  have hstep :
      (tensorProd ρs * (cyclicPermMatrix n k ι)ᴴ).trace =
        (cyclicPermMatrix n k ι * tensorProd (fun i ↦ (ρs i)ᵀ)).trace := by
    simp only [Matrix.trace, Matrix.diag, mul_cyclicPermMatrix_conjTranspose_apply,
      cyclicPermMatrix_mul_apply, tensorProd_apply, Matrix.transpose_apply]
  rw [hstep]
  exact trace_cyclicPermMatrix_mul_tensorProd hk1 hkn (fun i ↦ (ρs i)ᵀ)
    fun i hi ↦ by rw [Matrix.trace_transpose]; exact hrest i hi

theorem trace_cyclicPermMatrix_mul_tensorPower {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ρ : Matrix ι ι ℂ} (htr : ρ.trace = 1) :
    (cyclicPermMatrix n k ι * tensorPower n ρ).trace = (ρ ^ k).trace := by
  rw [tensorPower_eq_tensorProd, trace_cyclicPermMatrix_mul_tensorProd hk1 hkn _ (fun _ _ ↦ htr),
    orderedProd_const]

theorem trace_tensorPower_mul_cyclicPermMatrix_conjTranspose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ρ : Matrix ι ι ℂ} (htr : ρ.trace = 1) :
    (tensorPower n ρ * (cyclicPermMatrix n k ι)ᴴ).trace = (ρ ^ k).trace := by
  rw [tensorPower_eq_tensorProd,
    trace_tensorProd_mul_cyclicPermMatrix_conjTranspose hk1 hkn _ (fun _ _ ↦ htr),
    orderedProd_const, ← Matrix.transpose_pow, Matrix.trace_transpose]

theorem trace_localFirstOp_cyclicPermMatrix_mul_tensorPower {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (M : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (htr : ρ.trace = 1) :
    (localFirstOp n (by omega) M * cyclicPermMatrix n k ι * tensorPower n ρ).trace =
      (M * ρ ^ k).trace := by
  have hcomm :
      (localFirstOp n (by omega) M * cyclicPermMatrix n k ι * tensorPower n ρ).trace =
        (cyclicPermMatrix n k ι * (tensorPower n ρ * localFirstOp n (by omega) M)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcomm, tensorPower_eq_tensorProd, localFirstOp_eq_tensorProd, tensorProd_mul]
  have hrest : ∀ i : Fin n, k ≤ i.1 →
      (ρ * if i = ⟨0, by omega⟩ then M else 1).trace = 1 := by
    intro i hi
    have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by simp [h] at hi; omega
    simp [hne, htr]
  rw [trace_cyclicPermMatrix_mul_tensorProd hk1 hkn _ hrest]
  have hord : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n),
      orderedProd m hmn (fun i : Fin n ↦ ρ * if i = ⟨0, by omega⟩ then M else 1) =
        ρ * M * ρ ^ (m - 1) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [orderedProd_succ, orderedProd_zero]
      · rw [orderedProd_succ, ih hr (by omega)]
        have hne : (⟨r, hmn⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceIte, Matrix.mul_one, Matrix.mul_assoc, Nat.add_sub_cancel]
        congr 2
        rw [← pow_succ, show r - 1 + 1 = r by omega]
  rw [hord k hk1 hkn, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← pow_succ, show k - 1 + 1 = k by omega]

theorem trace_localFirstOp_tensorPower_mul_cyclicPermMatrix_conjTranspose {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (M : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (htr : ρ.trace = 1) :
    (localFirstOp n (by omega) M * tensorPower n ρ * (cyclicPermMatrix n k ι)ᴴ).trace =
      (M * ρ ^ k).trace := by
  rw [localFirstOp_eq_tensorProd, tensorPower_eq_tensorProd, tensorProd_mul]
  have hrest : ∀ i : Fin n, k ≤ i.1 →
      ((if i = ⟨0, by omega⟩ then M else 1) * ρ).trace = 1 := by
    intro i hi
    have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by simp [h] at hi; omega
    simp [hne, htr]
  rw [trace_tensorProd_mul_cyclicPermMatrix_conjTranspose hk1 hkn _ hrest]
  have hord : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n),
      orderedProd m hmn (fun i : Fin n ↦ ((if i = ⟨0, by omega⟩ then M else 1) * ρ)ᵀ) =
        (M * ρ)ᵀ * (ρᵀ) ^ (m - 1) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [orderedProd_succ, orderedProd_zero]
      · rw [orderedProd_succ, ih hr (by omega)]
        have hne : (⟨r, hmn⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceIte, Matrix.one_mul, Matrix.mul_assoc, Nat.add_sub_cancel]
        congr 1
        rw [← pow_succ, show r - 1 + 1 = r by omega]
  rw [hord k hk1 hkn, ← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]

end CyclicTraceTrick

section CircuitAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ctrlPermUnitary_mem_unitaryGroup (n k : ℕ) :
    ctrlPermUnitary n k ι ∈ Matrix.unitaryGroup (Bool × (Fin n → ι)) ℂ := by
  have hP := Matrix.mem_unitaryGroup_iff.mp (cyclicPermMatrix_mem_unitaryGroup (ι := ι) n k)
  rw [Matrix.star_eq_conjTranspose] at hP
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨b₁, f₁⟩ ⟨b₂, f₂⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
  cases b₁ <;> cases b₂
  · simp only [Fintype.sum_bool, conjTranspose_apply, ctrlPermUnitary_apply,
      Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.one_apply, Prod.mk.injEq, true_and, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ]
    by_cases h : f₁ = f₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [conjTranspose_apply, ctrlPermUnitary_apply]
  · simp [conjTranspose_apply, ctrlPermUnitary_apply]
  · simp only [Fintype.sum_bool, conjTranspose_apply, ctrlPermUnitary_apply,
      Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.one_apply, Prod.mk.injEq, true_and]
    have hmul := congrFun (congrFun hP f₁) f₂
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hmul

theorem qsfBranchUnitary_mem_unitaryGroup (n k : ℕ) (θ : ℝ) :
    qsfBranchUnitary n k θ ι ∈ Matrix.unitaryGroup (Bool × (Fin n → ι)) ℂ := by
  rw [qsfBranchUnitary_eq_mul]
  exact Submonoid.mul_mem _ (ctrlPermUnitary_mem_unitaryGroup n k)
    (kronecker_mem_unitaryGroup (ryGate_mem_unitaryGroup θ) (one_mem _))

theorem qsfBlockDiagUnitary_mem_unitaryGroup {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Us : Fin n → Matrix κ κ ℂ} (hUs : ∀ j, Us j ∈ Matrix.unitaryGroup κ ℂ) :
    qsfBlockDiagUnitary Us ∈ Matrix.unitaryGroup (Fin n × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, qsfBlockDiagUnitary_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    have hsum : ∀ j : Fin n,
        (∑ y : κ, (if j₁ = j then Us j₁ x₁ y else 0) *
          star (if j₁ = j then Us j₁ x₂ y else 0)) =
        if j₁ = j then (Us j₁ * (Us j₁)ᴴ) x₁ x₂ else 0 := by
      intro j
      by_cases h : j₁ = j
      · subst h
        simp only [↓reduceIte, Matrix.mul_apply, conjTranspose_apply]
      · simp [h]
    simp_rw [hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hu := Matrix.mem_unitaryGroup_iff.mp (hUs j₁)
    rw [Matrix.star_eq_conjTranspose] at hu
    rw [hu, Matrix.one_apply, Matrix.one_apply]
    simp
  · rw [Matrix.one_apply_ne (fun h ↦ hj (congrArg Prod.fst h))]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : j₁ = j
    · subst h1; simp [Ne.symm hj]
    · simp [h1]

theorem qsfSingleCtrlUnitary_mem_unitaryGroup {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : Fin n) {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    qsfSingleCtrlUnitary k U ∈ Matrix.unitaryGroup (Fin n × κ) ℂ := by
  have heq : qsfSingleCtrlUnitary k U =
      qsfBlockDiagUnitary (fun j ↦ if j = k then U else 1) := by
    ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hk : j₁ = k
      · subst hk; simp [qsfSingleCtrlUnitary_apply, qsfBlockDiagUnitary_apply]
      · simp [qsfSingleCtrlUnitary_apply, qsfBlockDiagUnitary_apply, hk]
    · simp [qsfSingleCtrlUnitary_apply, qsfBlockDiagUnitary_apply, hj]
  rw [heq]
  refine qsfBlockDiagUnitary_mem_unitaryGroup fun j ↦ ?_
  split_ifs
  · exact hU
  · exact one_mem _

theorem qsfBlockDiagUnitary_mul {n : ℕ} {κ : Type*} [Fintype κ]
    (Us Vs : Fin n → Matrix κ κ ℂ) :
    qsfBlockDiagUnitary Us * qsfBlockDiagUnitary Vs =
      qsfBlockDiagUnitary (fun j ↦ Us j * Vs j) := by
  ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [qsfBlockDiagUnitary_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    have hstep : ∀ j : Fin n,
        (∑ y : κ, (if j₁ = j then Us j₁ x₁ y else 0) * (if j = j₁ then Vs j y x₂ else 0)) =
        if j₁ = j then (Us j₁ * Vs j₁) x₁ x₂ else 0 := by
      intro j
      by_cases h : j₁ = j
      · subst h; simp [Matrix.mul_apply]
      · simp [h]
    simp_rw [hstep]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : j₁ = j
    · subst h1; simp [hj]
    · simp [h1]

/-- Exact product identity $\prod_{k=0}^{n-1} C^k\text{-}U_k = \bigoplus_{k=0}^{n-1} U_k$
(`main.tex:548`). -/
theorem list_prod_qsfSingleCtrlUnitary {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Us : Fin n → Matrix κ κ ℂ) :
    ((List.finRange n).map fun k ↦ qsfSingleCtrlUnitary k (Us k)).prod =
      qsfBlockDiagUnitary Us := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun k ↦ qsfSingleCtrlUnitary k (Us k)).prod =
        qsfBlockDiagUnitary (fun j ↦ if j ∈ l then Us j else 1) := by
    intro l hl
    induction l with
    | nil =>
      ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
      by_cases hj : j₁ = j₂
      · subst hj; simp [qsfBlockDiagUnitary_apply, Matrix.one_apply]
      · simp [qsfBlockDiagUnitary_apply, hj]
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, ih hl.2]
      have ha : qsfSingleCtrlUnitary a (Us a) =
          qsfBlockDiagUnitary (fun j ↦ if j = a then Us a else 1) := by
        ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
        by_cases hj : j₁ = j₂
        · subst hj
          by_cases hja : j₁ = a
          · subst hja; simp [qsfSingleCtrlUnitary_apply, qsfBlockDiagUnitary_apply]
          · simp [qsfSingleCtrlUnitary_apply, qsfBlockDiagUnitary_apply, hja]
        · simp [qsfSingleCtrlUnitary_apply, qsfBlockDiagUnitary_apply, hj]
      rw [ha, qsfBlockDiagUnitary_mul]
      congr 1
      ext j x y
      by_cases hja : j = a
      · subst hja
        simp [hl.1]
      · simp [hja]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext j x y
  simp

theorem qsfStatePrepUnitary_mem_unitaryGroup {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    qsfStatePrepUnitary hn α ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [qsfStatePrepUnitary_eq_householder]
  exact householderFromZero_mem_unitaryGroup hn _

theorem qsfStatePrepUnitary_col_zero {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) (j : Fin n) :
    qsfStatePrepUnitary hn α j ⟨0, hn⟩ = ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) := by
  rw [qsfStatePrepUnitary_eq_householder]
  refine householderFromZero_col_zero hn ?_ j
  have hterm : ∀ k : Fin n, Real.sqrt (|α k| / coeffL1Norm α) ^ 2 = |α k| / coeffL1Norm α :=
    fun k ↦ Real.sq_sqrt (div_nonneg (abs_nonneg _) hγ.le)
  simp_rw [hterm, ← Finset.sum_div, ← coeffL1Norm_eq_sum]
  exact div_self hγ.ne'

theorem qsfCircuitUnitary_mem_unitaryGroup {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ) :
    qsfCircuitUnitary hn α θ ι ∈ Matrix.unitaryGroup (Fin n × (Bool × (Fin n → ι))) ℂ := by
  rw [qsfCircuitUnitary_eq_mul]
  exact Submonoid.mul_mem _
    (qsfBlockDiagUnitary_mem_unitaryGroup fun j ↦ qsfBranchUnitary_mem_unitaryGroup n (j.1 + 1) _)
    (kronecker_mem_unitaryGroup (qsfStatePrepUnitary_mem_unitaryGroup hn α) (one_mem _))

/-- Generic block-structured QSF output state `U (|0⟩⟨0|_A ⊗ σ) Uᴴ` for any state-preparation
matrix `V` and controlled unitaries `Us` (`main.tex:552`, `832`). -/
noncomputable def generalQsfOutput {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) (Us : Fin n → Matrix κ κ ℂ) (σ : Matrix κ κ ℂ) :
    Matrix (Fin n × κ) (Fin n × κ) ℂ :=
  let U := qsfBlockDiagUnitary Us * (V ⊗ₖ (1 : Matrix κ κ ℂ))
  U * (basisProj ⟨0, hn⟩ ⊗ₖ σ) * Uᴴ

/-- Exact entrywise formula for the output density matrix after applying $V$ and
$\bigoplus_{j=0}^{n-1} U_j$ (Eq. (2) at `main.tex:552` and Eq. (S1) at `main.tex:832`). -/
theorem generalQsfOutput_apply {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) (Us : Fin n → Matrix κ κ ℂ) (σ : Matrix κ κ ℂ)
    (j k : Fin n) (x y : κ) :
    generalQsfOutput hn V Us σ (j, x) (k, y) =
      (V j ⟨0, hn⟩ * star (V k ⟨0, hn⟩)) * (Us j * σ * (Us k)ᴴ) x y := by
  unfold generalQsfOutput
  have hU_apply : ∀ (a b : Fin n) (u v : κ),
      (qsfBlockDiagUnitary Us * (V ⊗ₖ (1 : Matrix κ κ ℂ))) (a, u) (b, v) =
        V a b * Us a u v := by
    intro a b u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ c : Fin n,
        (∑ w : κ, qsfBlockDiagUnitary Us (a, u) (c, w) *
          (V ⊗ₖ (1 : Matrix κ κ ℂ)) (c, w) (b, v)) =
        if a = c then V a b * Us a u v else 0 := by
      intro c
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte, qsfBlockDiagUnitary_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ v]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      · simp only [hac, ↓reduceIte, qsfBlockDiagUnitary_apply, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hleft : ∀ (a : Fin n) (u v : κ),
      ((qsfBlockDiagUnitary Us * (V ⊗ₖ (1 : Matrix κ κ ℂ))) *
        (basisProj ⟨0, hn⟩ ⊗ₖ σ)) (j, x) (a, v) =
      if a = ⟨0, hn⟩ then V j ⟨0, hn⟩ * (Us j * σ) x v else 0 := by
    intro a _ v
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases ha : a = ⟨0, hn⟩
    · subst ha
      simp only [↓reduceIte, hU_apply, Matrix.kroneckerMap_apply, basisProj_apply,
        and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      have hterm : ∀ b : Fin n,
          (∑ w : κ, if b = ⟨0, hn⟩ then V j b * Us j x w * σ w v else 0) =
          if b = ⟨0, hn⟩ then V j ⟨0, hn⟩ * (Us j * σ) x v else 0 := by
        intro b
        by_cases hb : b = ⟨0, hn⟩
        · subst hb
          simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        · simp [hb]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [ha, ↓reduceIte, Matrix.kroneckerMap_apply, basisProj_apply,
        and_false, zero_mul, mul_zero, Finset.sum_const_zero]
  have houter : ∀ a : Fin n,
      (∑ v : κ,
        ((qsfBlockDiagUnitary Us * (V ⊗ₖ (1 : Matrix κ κ ℂ))) *
          (basisProj ⟨0, hn⟩ ⊗ₖ σ)) (j, x) (a, v) *
        (qsfBlockDiagUnitary Us * (V ⊗ₖ (1 : Matrix κ κ ℂ)))ᴴ (a, v) (k, y)) =
      if a = ⟨0, hn⟩ then (V j ⟨0, hn⟩ * star (V k ⟨0, hn⟩)) * (Us j * σ * (Us k)ᴴ) x y
      else 0 := by
    intro a
    by_cases ha : a = ⟨0, hn⟩
    · subst ha
      simp only [↓reduceIte, hleft _ x, conjTranspose_apply, hU_apply, star_mul']
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by
        simp only [conjTranspose_apply]
        ring
    · simp only [ha, ↓reduceIte, hleft _ x, zero_mul, Finset.sum_const_zero]
  simp_rw [houter]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Tracing out the control register $A$ leaves the convex mixture
$\sum_{j=0}^{n-1} |V_{j,0}|^2 U_j \sigma U_j^\dagger$. -/
theorem partialTraceLeft_generalQsfOutput {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ) (Us : Fin n → Matrix κ κ ℂ)
    (σ : Matrix κ κ ℂ) :
    Cslib.Quantum.partialTraceLeft (generalQsfOutput hn V Us σ) =
      ∑ j : Fin n, (V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩)) • (Us j * σ * (Us j)ᴴ) := by
  ext x y
  rw [Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [generalQsfOutput_apply, Matrix.smul_apply, smul_eq_mul]

theorem isDensityMatrix_generalQsfOutput {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {Us : Fin n → Matrix κ κ ℂ} (hUs : ∀ j, Us j ∈ Matrix.unitaryGroup κ ℂ)
    {σ : Matrix κ κ ℂ} (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.IsDensityMatrix (generalQsfOutput hn V Us σ) := by
  have hinit : Cslib.Quantum.IsDensityMatrix (basisProj ⟨0, hn⟩ ⊗ₖ σ) :=
    { posSemidef := (isDensityMatrix_basisProj ⟨0, hn⟩).posSemidef.kronecker hσ.posSemidef
      trace_eq_one := by
        rw [Matrix.trace_kronecker, (isDensityMatrix_basisProj ⟨0, hn⟩).trace_eq_one,
          hσ.trace_eq_one, mul_one] }
  have hU : qsfBlockDiagUnitary Us * (V ⊗ₖ (1 : Matrix κ κ ℂ)) ∈
      Matrix.unitaryGroup (Fin n × κ) ℂ :=
    Submonoid.mul_mem _ (qsfBlockDiagUnitary_mem_unitaryGroup hUs)
      (kronecker_mem_unitaryGroup hV (one_mem _))
  exact hinit.conj_unitary hU

/-- Single-branch entry computation: on `ket0Proj ⊗ₖ τ`, conjugating by `qsfBranchUnitary n k θ ι`
produces the exact $2 \times 2$ block matrix on $A'$ with off-diagonal blocks
$\frac{\sin\theta}{2} \tau P_k^\dagger$ and $\frac{\sin\theta}{2} P_k \tau$. -/
theorem qsfBranchUnitary_conj_apply (n k : ℕ) (θ : ℝ) (τ : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (b₁ b₂ : Bool) (f₁ f₂ : Fin n → ι) :
    (qsfBranchUnitary n k θ ι * (ket0Proj ⊗ₖ τ) * (qsfBranchUnitary n k θ ι)ᴴ) (b₁, f₁) (b₂, f₂) =
      match b₁, b₂ with
      | false, false => ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * τ f₁ f₂
      | false, true  =>
          ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) * (τ * (cyclicPermMatrix n k ι)ᴴ) f₁ f₂
      | true,  false =>
          ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * (cyclicPermMatrix n k ι * τ) f₁ f₂
      | true,  true  =>
          ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) *
            (cyclicPermMatrix n k ι * τ * (cyclicPermMatrix n k ι)ᴴ) f₁ f₂ := by
  have hcol0 : ∀ (b : Bool) (f g : Fin n → ι),
      qsfBranchUnitary n k θ ι (b, f) (false, g) =
        if b then (Real.sin (θ / 2) : ℂ) * cyclicPermMatrix n k ι f g
        else (Real.cos (θ / 2) : ℂ) * (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) f g := by
    intro b f g
    rw [qsfBranchUnitary_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b
    · simp only [ctrlPermUnitary_apply, Bool.false_eq_true, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.kroneckerMap_apply, ryGate_false_false]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    · simp only [ctrlPermUnitary_apply, Bool.true_eq_false, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.kroneckerMap_apply, ryGate_true_false]
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
  have hleft : ∀ (b c : Bool) (f g : Fin n → ι),
      (qsfBranchUnitary n k θ ι * (ket0Proj ⊗ₖ τ)) (b, f) (c, g) =
        if c = false then
          (if b then (Real.sin (θ / 2) : ℂ) * (cyclicPermMatrix n k ι * τ) f g
            else (Real.cos (θ / 2) : ℂ) * τ f g)
        else 0 := by
    intro b c f g
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases c
    · simp only [↓reduceIte, Matrix.kroneckerMap_apply, ket0Proj_apply,
        Bool.true_eq_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
        true_and, one_mul, hcol0]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      · simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, Matrix.mul_apply]
    · simp [Matrix.kroneckerMap_apply, ket0Proj_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hleft, Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
    conjTranspose_apply, hcol0]
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    have h1 : ∀ x : Fin n → ι,
        (starRingEnd ℂ) ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) f₂ x) =
          (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) x f₂ := by
      intro x
      by_cases h : f₂ = x
      · subst h; rw [Matrix.one_apply_eq, map_one]
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), map_zero]
    simp_rw [h1]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    push_cast
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    push_cast
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    have h1 : ∀ x : Fin n → ι,
        (starRingEnd ℂ) ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) f₂ x) =
          (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) x f₂ := by
      intro x
      by_cases h : f₂ = x
      · subst h; rw [Matrix.one_apply_eq, map_one]
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), map_zero]
    simp_rw [h1]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    push_cast
    ring
  · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    push_cast
    ring

/-- Joint observable trace formula on a single branch $U_k$:
$\mathrm{Tr}((X_{A'} \otimes M) U_k (\ket{0}\bra{0}_{A'} \otimes \tau) U_k^\dagger)
 = \frac{\sin\theta}{2}\mathrm{Tr}(M P_k \tau + M \tau P_k^\dagger)$. -/
theorem trace_pauliX_kronecker_branch (n k : ℕ) (θ : ℝ)
    (M τ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    ((Cslib.Quantum.pauliX ⊗ₖ M) *
      (qsfBranchUnitary n k θ ι * (ket0Proj ⊗ₖ τ) * (qsfBranchUnitary n k θ ι)ᴴ)).trace =
      ((Real.sin θ / 2 : ℝ) : ℂ) *
        ((M * cyclicPermMatrix n k ι * τ).trace +
          (M * τ * (cyclicPermMatrix n k ι)ᴴ).trace) := by
  have hsin : (Real.sin θ / 2 : ℝ) = Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  set B := qsfBranchUnitary n k θ ι * (ket0Proj ⊗ₖ τ) * (qsfBranchUnitary n k θ ι)ᴴ
  have hB : ∀ b₁ b₂ f₁ f₂, B (b₁, f₁) (b₂, f₂) =
      match b₁, b₂ with
      | false, false => ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * τ f₁ f₂
      | false, true  =>
          ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) * (τ * (cyclicPermMatrix n k ι)ᴴ) f₁ f₂
      | true,  false =>
          ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * (cyclicPermMatrix n k ι * τ) f₁ f₂
      | true,  true  =>
          ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) *
            (cyclicPermMatrix n k ι * τ * (cyclicPermMatrix n k ι)ᴴ) f₁ f₂ :=
    qsfBranchUnitary_conj_apply n k θ τ
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.kroneckerMap_apply, Cslib.Quantum.pauliX_apply, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, Finset.sum_const_zero,
    zero_add, add_zero, hB]
  have h1 : ∀ f₁ : Fin n → ι,
      (∑ f₂ : Fin n → ι, M f₁ f₂ *
        (((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * (cyclicPermMatrix n k ι * τ) f₂ f₁)) =
      ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
        (M * (cyclicPermMatrix n k ι * τ)) f₁ f₁ := by
    intro f₁
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₂ _ ↦ by ring
  have h2 : ∀ f₁ : Fin n → ι,
      (∑ f₂ : Fin n → ι, M f₁ f₂ *
        (((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) *
          (τ * (cyclicPermMatrix n k ι)ᴴ) f₂ f₁)) =
      ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
        (M * (τ * (cyclicPermMatrix n k ι)ᴴ)) f₁ f₁ := by
    intro f₁
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₂ _ ↦ by
      rw [mul_comm (Real.cos (θ / 2)) (Real.sin (θ / 2))]
      ring
  have hsum1 :
      ∑ f₁ : Fin n → ι, ∑ f₂ : Fin n → ι, M f₁ f₂ *
        (((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) *
          (τ * (cyclicPermMatrix n k ι)ᴴ) f₂ f₁) =
      ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
        (M * τ * (cyclicPermMatrix n k ι)ᴴ).trace := by
    simp_rw [h2, ← Finset.mul_sum, ← Matrix.mul_assoc]
    rfl
  have hsum2 :
      ∑ f₁ : Fin n → ι, ∑ f₂ : Fin n → ι, M f₁ f₂ *
        (((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * (cyclicPermMatrix n k ι * τ) f₂ f₁) =
      ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
        (M * cyclicPermMatrix n k ι * τ).trace := by
    simp_rw [h1, ← Finset.mul_sum, ← Matrix.mul_assoc]
    rfl
  simp_rw [← Matrix.mul_apply]
  rw [hsum1, hsum2, hsin, ← mul_add, add_comm]

/-- Reduced ancilla density matrix $\sigma_{\mathrm{out}} = \mathrm{Tr}_{AB}(U (\ket{0}\bra{0}_{A'A}
\otimes \rho^{\otimes n}) U^\dagger)$ on system $A'$ (`main.tex:564`). -/
noncomputable def generalQsfReducedAncilla {n : ℕ} (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) (kIdx : Fin n → ℕ) (θ : Fin n → ℝ)
    (τ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix Bool Bool ℂ :=
  Cslib.Quantum.partialTraceRight
    (Cslib.Quantum.partialTraceLeft
      (generalQsfOutput hn V
        (fun j ↦ qsfBranchUnitary n (kIdx j) (θ j) ι) (ket0Proj ⊗ₖ τ)))

theorem isDensityMatrix_generalQsfReducedAncilla {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (kIdx : Fin n → ℕ) (θ : Fin n → ℝ)
    {τ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hτ : Cslib.Quantum.IsDensityMatrix τ) :
    Cslib.Quantum.IsDensityMatrix (generalQsfReducedAncilla hn V kIdx θ τ) := by
  have hinit : Cslib.Quantum.IsDensityMatrix (ket0Proj ⊗ₖ τ) :=
    { posSemidef := isDensityMatrix_ket0Proj.posSemidef.kronecker hτ.posSemidef
      trace_eq_one := by
        rw [Matrix.trace_kronecker, isDensityMatrix_ket0Proj.trace_eq_one,
          hτ.trace_eq_one, mul_one] }
  have hfull := isDensityMatrix_generalQsfOutput hn hV
    (fun j ↦ qsfBranchUnitary_mem_unitaryGroup n (kIdx j) (θ j)) hinit
  exact hfull.partialTraceLeft.partialTraceRight

/-- Master Pauli-$X$ expectation value on `generalQsfReducedAncilla` (`main.tex:557`, `837`). -/
theorem trace_pauliX_generalQsfReducedAncilla {n : ℕ} (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) (kIdx : Fin n → ℕ) (θ : Fin n → ℝ)
    (τ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (Cslib.Quantum.pauliX * generalQsfReducedAncilla hn V kIdx θ τ).trace =
      ∑ j : Fin n,
        (V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩)) * (((Real.sin (θ j) / 2 : ℝ) : ℂ) *
          ((cyclicPermMatrix n (kIdx j) ι * τ).trace +
            (τ * (cyclicPermMatrix n (kIdx j) ι)ᴴ).trace)) := by
  unfold generalQsfReducedAncilla
  rw [partialTraceLeft_generalQsfOutput, Cslib.Quantum.partialTraceRight_sum, Matrix.mul_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Cslib.Quantum.partialTraceRight_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have htr : ∀ σ : Matrix (Bool × (Fin n → ι)) (Bool × (Fin n → ι)) ℂ,
      (Cslib.Quantum.pauliX * Cslib.Quantum.partialTraceRight σ).trace =
        ((Cslib.Quantum.pauliX ⊗ₖ (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)) * σ).trace := by
    intro σ
    rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Cslib.Quantum.partialTraceRight_apply, Matrix.kroneckerMap_apply, Cslib.Quantum.pauliX_apply,
      Matrix.one_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
  rw [htr, trace_pauliX_kronecker_branch]
  simp only [Matrix.one_mul]

/-- Output density matrix of the standard QSF circuit (Theorem 1, `main.tex:548`, `552`). -/
noncomputable def qsfOutputState {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin n × (Bool × (Fin n → ι))) (Fin n × (Bool × (Fin n → ι))) ℂ :=
  generalQsfOutput hn (qsfStatePrepUnitary hn α)
    (fun j ↦ qsfBranchUnitary n (j.1 + 1) (θ j) ι) (ket0Proj ⊗ₖ tensorPower n ρ)

/-- Reduced ancilla density matrix $\sigma_{\mathrm{out}}$ on system $A'$ for the standard QSF
circuit (`main.tex:564`). -/
noncomputable def qsfReducedAncilla {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ) (ρ : Matrix ι ι ℂ) :
    Matrix Bool Bool ℂ :=
  generalQsfReducedAncilla hn (qsfStatePrepUnitary hn α)
    (fun j ↦ j.1 + 1) θ (tensorPower n ρ)

theorem isDensityMatrix_qsfReducedAncilla {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (qsfReducedAncilla hn α θ ρ) :=
  isDensityMatrix_generalQsfReducedAncilla hn (qsfStatePrepUnitary_mem_unitaryGroup hn α)
    (fun j ↦ j.1 + 1) θ (isDensityMatrix_tensorPower n hρ)

/-- Pauli-$X$ outcome PMF of one run of the standard QSF circuit (`main.tex:564`). -/
noncomputable def qsfOutcomePMF {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) : PMF Bool :=
  pauliXPOVM.measureDensity (qsfReducedAncilla hn α θ ρ)
    (isDensityMatrix_qsfReducedAncilla hn α θ hρ)

theorem qsfOutcomePMF_eq_measureDensity {n : ℕ} (hn : 0 < n) (α θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    qsfOutcomePMF hn α θ hρ =
      pauliXPOVM.measureDensity (qsfReducedAncilla hn α θ ρ)
        (isDensityMatrix_qsfReducedAncilla hn α θ hρ) := by
  rfl

/-- **Equation (3) (`main.tex:557`)**: exact Pauli-$X$ expectation value for arbitrary angles `θ`:
$\langle X_{A'} \rangle = \sum_{j=1}^n \frac{|\alpha_j| \sin\theta_j}{\gamma} \mathrm{Tr}(\rho^j)$.
-/
theorem qsf_pauliX_expectation_angles {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) (θ : Fin n → ℝ) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (Cslib.Quantum.pauliX * qsfReducedAncilla hn α θ ρ).trace =
      ∑ j : Fin n,
        (((|α j| * Real.sin (θ j) / coeffL1Norm α : ℝ) : ℂ) * (ρ ^ (j.1 + 1)).trace) := by
  unfold qsfReducedAncilla
  rw [trace_pauliX_generalQsfReducedAncilla]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [qsfStatePrepUnitary_col_zero hn hγ j, Complex.star_def, Complex.conj_ofReal,
    trace_cyclicPermMatrix_mul_tensorPower (by omega) (by omega) hρ.trace_eq_one,
    trace_tensorPower_mul_cyclicPermMatrix_conjTranspose (by omega) (by omega) hρ.trace_eq_one]
  have hsq : ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) *
      ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) =
      ((|α j| / coeffL1Norm α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hγ.le)]
  rw [hsq]
  push_cast
  ring

/-- **Equation (3) specialized to $\theta_j = \mathrm{sign}(\alpha_j)\pi/2$ (`main.tex:560-561`)**:
$\langle X_{A'} \rangle = f_n(\rho) / \gamma$. -/
theorem qsf_pauliX_expectation {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (Cslib.Quantum.pauliX * qsfReducedAncilla hn α (fun j ↦ qsfAngle (α j)) ρ).trace.re =
      polyStateFn α ρ / coeffL1Norm α := by
  rw [qsf_pauliX_expectation_angles hn hγ _ hρ, Complex.re_sum, polyStateFn_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_mul_sin_qsfAngle, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

theorem sum_qsfOutcomePMF_mul_outcomeSign {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∑ b : Bool, (qsfOutcomePMF hn α (fun j ↦ qsfAngle (α j)) hρ b).toReal * outcomeSign b =
      polyStateFn α ρ / coeffL1Norm α := by
  rw [qsfOutcomePMF, sum_pauliXPOVM_mul_outcomeSign, qsf_pauliX_expectation hn hγ hρ]

private theorem trace_one_kronecker_mul {n : ℕ} {κ : Type*} [Fintype κ] (O : Matrix κ κ ℂ)
    (σ : Matrix (Fin n × κ) (Fin n × κ) ℂ) :
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ O) * σ).trace =
      (O * Cslib.Quantum.partialTraceLeft σ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Cslib.Quantum.partialTraceLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : ∀ j : Fin n,
      ∑ k : Fin n, ∑ y : κ, (if j = k then O x y * σ (k, y) (j, x) else 0) =
      ∑ y : κ, O x y * σ (j, y) (j, x) := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ by simp
  simp_rw [hinner]
  rw [Finset.sum_comm]

/-- **Remark 1 (`main.tex:568-569`)**: measuring $X_{A'} \otimes M_{B_1}$ on the QSF output state
yields $\langle X_{A'} \otimes M_{B_1} \rangle = \frac{1}{\gamma} \mathrm{Tr}(M F_n(\rho))$ where
$F_n(\rho) = \sum_{j=1}^n \alpha_j \rho^j$. -/
theorem remark1_polyStateOp_expectation {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) (M : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
        (Cslib.Quantum.pauliX ⊗ₖ localFirstOp n hn M)) *
      qsfOutputState hn α (fun j ↦ qsfAngle (α j)) ρ).trace =
      ((coeffL1Norm α : ℂ)⁻¹) * (M * polyStateOp α ρ).trace := by
  rw [trace_one_kronecker_mul, qsfOutputState, partialTraceLeft_generalQsfOutput, Matrix.mul_sum,
    Matrix.trace_sum, polyStateOp_eq_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliX_kronecker_branch,
    qsfStatePrepUnitary_col_zero hn hγ j, Complex.star_def, Complex.conj_ofReal,
    trace_localFirstOp_cyclicPermMatrix_mul_tensorPower (by omega) (by omega) M hρ.trace_eq_one,
    trace_localFirstOp_tensorPower_mul_cyclicPermMatrix_conjTranspose (by omega) (by omega) M
      hρ.trace_eq_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hsq : ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) *
      ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) =
      ((|α j| / coeffL1Norm α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hγ.le)]
  rw [hsq]
  have hsin : (((|α j| : ℝ) : ℂ)) * ((Real.sin (qsfAngle (α j)) : ℝ) : ℂ) = (α j : ℂ) := by
    exact_mod_cast abs_mul_sin_qsfAngle (α j)
  have hstep :
      ((|α j| / coeffL1Norm α : ℝ) : ℂ) *
        (((Real.sin (qsfAngle (α j)) / 2 : ℝ) : ℂ) *
          ((M * ρ ^ (j.1 + 1)).trace + (M * ρ ^ (j.1 + 1)).trace)) =
      ((coeffL1Norm α : ℂ)⁻¹) *
        ((((|α j| : ℝ) : ℂ)) * ((Real.sin (qsfAngle (α j)) : ℝ) : ℂ)) *
        (M * ρ ^ (j.1 + 1)).trace := by
    push_cast
    ring
  rw [hstep, hsin]
  ring

end CircuitAnalysis

section PostMeasurementAndRecycling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized post-measurement state on system $B$ after observing Pauli-$X$ outcome `b : Bool`
on $A'$ and Pauli-$Z$ computational-basis outcome `j : Fin n` on $A$ (`main.tex:576-579`). -/
noncomputable def qsfUnnormPostState {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (ρ : Matrix ι ι ℂ)
    (b : Bool) (j : Fin n) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  let θ := fun k : Fin n ↦ qsfAngle (α k)
  let σ := qsfOutputState hn α θ ρ
  Matrix.of fun f g ↦
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      pauliXPOVM.effect b b₁ b₂ * σ (j, b₂, f) (j, b₁, g)

/-- **Equation (4) unnormalized form (`main.tex:576-579`)**:
$\tilde{\sigma}_{\pm, j} = \frac{|\alpha_j|}{2\gamma}\left(\rho^{\otimes n} \pm \frac{1}{2}
\mathrm{sign}(\alpha_j)(P_j \rho^{\otimes n} + \rho^{\otimes n} P_j^\dagger)\right)$
(for `α j ≠ 0`, where $\sin(\theta_j) = \mathrm{sign}(\alpha_j)$). -/
theorem qsfUnnormPostState_eq {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) (ρ : Matrix ι ι ℂ) (b : Bool) (j : Fin n) (hαj : α j ≠ 0) :
    qsfUnnormPostState hn α ρ b j =
      ((|α j| / (2 * coeffL1Norm α) : ℝ) : ℂ) •
        (tensorPower n ρ +
          ((outcomeSign b * Real.sin (qsfAngle (α j)) / 2 : ℝ) : ℂ) •
            (cyclicPermMatrix n (j.1 + 1) ι * tensorPower n ρ +
              tensorPower n ρ * (cyclicPermMatrix n (j.1 + 1) ι)ᴴ)) := by
  have hcos_sq : Real.cos (qsfAngle (α j) / 2) ^ 2 = 1 / 2 := cos_sq_qsfAngle_div_two hαj
  have hsin_sq : Real.sin (qsfAngle (α j) / 2) ^ 2 = 1 / 2 := by
    linarith [Real.cos_sq_add_sin_sq (qsfAngle (α j) / 2)]
  have hsin_prod :
      Real.sin (qsfAngle (α j) / 2) * Real.cos (qsfAngle (α j) / 2) =
        Real.sin (qsfAngle (α j)) / 2 := by
    have h := Real.sin_two_mul (qsfAngle (α j) / 2)
    rw [show 2 * (qsfAngle (α j) / 2) = qsfAngle (α j) by ring] at h
    linarith
  have hsq : ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) *
      ((Real.sqrt (|α j| / coeffL1Norm α) : ℝ) : ℂ) =
      ((|α j| / coeffL1Norm α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hγ.le)]
  have hconjP := cyclicPermMatrix_conj_tensorPower n (j.1 + 1) ρ
  ext f g
  unfold qsfUnnormPostState qsfOutputState
  simp only [Matrix.of_apply, generalQsfOutput_apply, qsfStatePrepUnitary_col_zero hn hγ j,
    Complex.star_def, Complex.conj_ofReal, hsq, Fintype.sum_bool, pauliXPOVM_effect,
    qsfBranchUnitary_conj_apply, hconjP, hcos_sq, hsin_sq,
    mul_comm (Real.cos (qsfAngle (α j) / 2)) (Real.sin (qsfAngle (α j) / 2)), hsin_prod,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  cases b <;>
    simp only [Bool.cond_false, Bool.cond_true, outcomeSign_false, outcomeSign_true,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Cslib.Quantum.pauliX_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, smul_eq_mul] <;>
    push_cast <;> ring

/-- Probability of measuring outcome `j` on register $A$ (summing over Pauli-$X$ outcomes `b`) is
$|\alpha_j| / \gamma$ (`main.tex:575`). -/
theorem qsf_prob_outcome_A {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (j : Fin n) (hαj : α j ≠ 0) :
    (∑ b : Bool, (qsfUnnormPostState hn α ρ b j).trace) = ((|α j| / coeffL1Norm α : ℝ) : ℂ) := by
  have hj1 : 1 ≤ j.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hjn : j.1 + 1 ≤ n := j.2
  simp only [Fintype.sum_bool, qsfUnnormPostState_eq hn hγ ρ _ j hαj, Matrix.trace_smul,
    Matrix.trace_add, tensorPower_trace, hρ.trace_eq_one, one_pow,
    trace_cyclicPermMatrix_mul_tensorPower hj1 hjn hρ.trace_eq_one,
    trace_tensorPower_mul_cyclicPermMatrix_conjTranspose hj1 hjn hρ.trace_eq_one,
    outcomeSign_false, outcomeSign_true, smul_eq_mul]
  push_cast
  ring

/-- Trace of the unnormalized post-measurement state $\tilde{\sigma}_{\pm, j}$:
$\mathrm{Tr}(\tilde{\sigma}_{\pm, j}) = \frac{|\alpha_j|}{2\gamma}(1 \pm \mathrm{sign}(\alpha_j)
\mathrm{Tr}(\rho^{j+1}))$ (`main.tex:578`). -/
theorem trace_qsfUnnormPostState {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (b : Bool) (j : Fin n) (hαj : α j ≠ 0) :
    (qsfUnnormPostState hn α ρ b j).trace =
      ((|α j| / (2 * coeffL1Norm α) : ℝ) : ℂ) *
        (1 + ((outcomeSign b * Real.sin (qsfAngle (α j)) : ℝ) : ℂ) * (ρ ^ (j.1 + 1)).trace) := by
  have hj1 : 1 ≤ j.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hjn : j.1 + 1 ≤ n := j.2
  rw [qsfUnnormPostState_eq hn hγ ρ b j hαj, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_add, tensorPower_trace, hρ.trace_eq_one, one_pow,
    trace_cyclicPermMatrix_mul_tensorPower hj1 hjn hρ.trace_eq_one,
    trace_tensorPower_mul_cyclicPermMatrix_conjTranspose hj1 hjn hρ.trace_eq_one,
    smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Partial trace over the first `k` subsystems (`0, ..., k - 1`) of an `n`-copy state on
`Fin n → ι`, returning the reduced state on the trailing `n - k` copies (`main.tex:580`). -/
noncomputable def partialTracePrefix (n k : ℕ) (hkn : k ≤ n)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin (n - k) → ι) (Fin (n - k) → ι) ℂ :=
  Cslib.Quantum.partialTraceLeft
    (σ.submatrix (splitFunEquiv ι n k hkn).symm (splitFunEquiv ι n k hkn).symm)

/-- **State recycling (`main.tex:580`, Algorithm 1 Step 4)**: tracing out the first `j + 1`
subsystems of the unnormalized post-measurement state $\tilde{\sigma}_{\pm, j}$ yields
$\mathrm{Tr}(\tilde{\sigma}_{\pm, j}) \cdot \rho^{\otimes (n - (j + 1))}$, so normalizing recovers
exactly $n - (j + 1)$ uncorrupted copies of $\rho$. -/
theorem partialTracePrefix_qsfUnnormPostState {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (b : Bool) (j : Fin n) (hαj : α j ≠ 0) :
    partialTracePrefix n (j.1 + 1) (by omega) (qsfUnnormPostState hn α ρ b j) =
      (qsfUnnormPostState hn α ρ b j).trace • tensorPower (n - (j.1 + 1)) ρ := by
  set k := j.1 + 1
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := j.2
  have htp : ∀ (f₁ g₁ : Fin k → ι) (f₂ g₂ : Fin (n - k) → ι),
      tensorPower n ρ ((splitFunEquiv ι n k hkn).symm (f₁, f₂))
        ((splitFunEquiv ι n k hkn).symm (g₁, g₂)) =
        tensorPower k ρ f₁ g₁ * tensorPower (n - k) ρ f₂ g₂ := by
    intro f₁ g₁ f₂ g₂
    simp only [tensorPower_apply]
    rw [← Equiv.prod_comp (splitFinEquiv n k hkn).symm, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [splitFunEquiv_symm_inl, splitFunEquiv_symm_inl]
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [splitFunEquiv_symm_inr, splitFunEquiv_symm_inr]
  have hcp_comp : ∀ (f₁ : Fin k → ι) (f₂ : Fin (n - k) → ι),
      (splitFunEquiv ι n k hkn).symm (f₁, f₂) ∘ cyclicPerm n k =
        (splitFunEquiv ι n k hkn).symm (f₁ ∘ cyclicPerm k k, f₂) := by
    intro f₁ f₂
    ext i
    simp only [Function.comp_apply]
    by_cases hi : i.1 < k
    · have h1 : cyclicPerm n k i =
          (splitFinEquiv n k hkn).symm (Sum.inl (cyclicPerm k k ⟨i.1, hi⟩)) := by
        apply Fin.ext
        have hrhs : ((splitFinEquiv n k hkn).symm (Sum.inl (cyclicPerm k k ⟨i.1, hi⟩))).1 =
            (cyclicPerm k k ⟨i.1, hi⟩).1 := rfl
        rw [hrhs]
        by_cases hi0 : i.1 = 0
        · have hL : (cyclicPerm n k i).1 = k - 1 := by
            have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hieq]; exact cyclicPerm_apply_zero hk1 hkn
          have hR : (cyclicPerm k k ⟨i.1, hi⟩).1 = k - 1 := by
            have hkeq : (⟨i.1, hi⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hkeq]; exact cyclicPerm_apply_zero hk1 le_rfl
          rw [hL, hR]
        · have hi1 : i.1 = (i.1 - 1) + 1 := by omega
          have hL : (cyclicPerm n k i).1 = i.1 - 1 := by
            have hieq : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext hi1
            rw [hieq]; exact cyclicPerm_apply_succ (i.1 - 1) (by omega) hkn
          have hR : (cyclicPerm k k ⟨i.1, hi⟩).1 = i.1 - 1 := by
            have hkeq : (⟨i.1, hi⟩ : Fin k) = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext hi1
            rw [hkeq]; exact cyclicPerm_apply_succ (i.1 - 1) (by omega) le_rfl
          rw [hL, hR]
      have h2 : i = (splitFinEquiv n k hkn).symm (Sum.inl ⟨i.1, hi⟩) := Fin.ext rfl
      rw [h1, splitFunEquiv_symm_inl]
      conv_rhs => rw [h2]
      rw [splitFunEquiv_symm_inl]
      rfl
    · have hfix : cyclicPerm n k i = i := cyclicPerm_apply_of_ge i (by omega)
      have h2 : i = (splitFinEquiv n k hkn).symm (Sum.inr ⟨i.1 - k, by omega⟩) :=
        Fin.ext (by change i.1 = k + (i.1 - k); omega)
      rw [hfix, h2, splitFunEquiv_symm_inr, splitFunEquiv_symm_inr]
  have hsum_tp : ∑ f₁ : Fin k → ι, tensorPower k ρ f₁ f₁ = 1 := by
    have h := tensorPower_trace k ρ
    rw [hρ.trace_eq_one, one_pow] at h
    simpa only [Matrix.trace, Matrix.diag] using h
  have hsum_cp1 : ∑ f₁ : Fin k → ι, tensorPower k ρ (f₁ ∘ cyclicPerm k k) f₁ = (ρ ^ k).trace := by
    have h := trace_cyclicPermMatrix_mul_tensorPower (n := k) (k := k) hk1 le_rfl hρ.trace_eq_one
    simpa only [Matrix.trace, Matrix.diag, cyclicPermMatrix_mul_apply] using h
  have hsum_cp2 : ∑ f₁ : Fin k → ι, tensorPower k ρ f₁ (f₁ ∘ cyclicPerm k k) = (ρ ^ k).trace := by
    have h := trace_tensorPower_mul_cyclicPermMatrix_conjTranspose (n := k) (k := k) hk1 le_rfl
      hρ.trace_eq_one
    simpa only [Matrix.trace, Matrix.diag, mul_cyclicPermMatrix_conjTranspose_apply] using h
  change partialTracePrefix n k hkn (qsfUnnormPostState hn α ρ b j) =
    (qsfUnnormPostState hn α ρ b j).trace • tensorPower (n - k) ρ
  ext f₂ g₂
  rw [partialTracePrefix, Cslib.Quantum.partialTraceLeft_apply, Matrix.smul_apply, smul_eq_mul,
    trace_qsfUnnormPostState hn hγ hρ b j hαj]
  have hpost : qsfUnnormPostState hn α ρ b j =
      ((|α j| / (2 * coeffL1Norm α) : ℝ) : ℂ) •
        (tensorPower n ρ +
          ((outcomeSign b * Real.sin (qsfAngle (α j)) / 2 : ℝ) : ℂ) •
            (cyclicPermMatrix n k ι * tensorPower n ρ +
              tensorPower n ρ * (cyclicPermMatrix n k ι)ᴴ)) :=
    qsfUnnormPostState_eq hn hγ ρ b j hαj
  simp only [Matrix.submatrix_apply, hpost, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    cyclicPermMatrix_mul_apply, mul_cyclicPermMatrix_conjTranspose_apply, hcp_comp, htp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hsum_tp, hsum_cp1, hsum_cp2]
  push_cast
  ring

end PostMeasurementAndRecycling

section HoeffdingAndTheorem1

/-- Generic Hoeffding concentration bound for any `PMF Bool` and rescaled sample mean
`qsfSampleMean s` (`main.tex:564`, `840`), proved directly from
`Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`. -/
theorem qsf_hoeffding_bound {M : ℕ} (p : PMF Bool) {s ε δ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ)
    (hM : 2 * s ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤ M) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ p).toOuterMeasure
      {ω | ε ≤ |qsfSampleMean s ω - s * ∑ b : Bool, (p b).toReal * outcomeSign b|} ≤
      ENNReal.ofReal δ := by
  have hevent :
      {ω : Fin M → Bool |
        ε ≤ |qsfSampleMean s ω - s * ∑ b : Bool, (p b).toReal * outcomeSign b|} =
      {ω : Fin M → Bool |
        ε / s ≤ |(∑ t : Fin M, outcomeSign (ω t)) / M -
          ∑ b : Bool, (p b).toReal * outcomeSign b|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, qsfSampleMean_eq_mul, ← mul_sub, abs_mul, abs_of_pos hs]
    exact (div_le_iff₀' hs).symm
  rw [hevent]
  refine (Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le p outcomeSign
    outcomeSign_abs_le_one (div_nonneg hε.le hs.le)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.log (2 / δ) ≤ (M : ℝ) * (ε / s) ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hM (show 0 ≤ (ε / s) ^ 2 / 2 by positivity)
    have hcancel : 2 * s ^ 2 / ε ^ 2 * Real.log (2 / δ) * ((ε / s) ^ 2 / 2) =
        Real.log (2 / δ) := by
      field_simp [hs.ne', hε.ne']
    linarith
  have hneg : -((M : ℝ) * (ε / s) ^ 2) / 2 ≤ -Real.log (2 / δ) := by linarith
  have hle : Real.exp (-((M : ℝ) * (ε / s) ^ 2) / 2) ≤ δ / 2 := by
    calc
      Real.exp (-((M : ℝ) * (ε / s) ^ 2) / 2) ≤ Real.exp (-Real.log (2 / δ)) :=
        Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [hδ.ne']
  linarith

/-- **Theorem 1 (`\label{thm:polynomial_transform_general}`, `main.tex:536-538`, exact explicit-γ
form)**: For any degree-$n$ polynomial $f_n(\rho) = \sum_{j=1}^n \alpha_j \mathrm{Tr}(\rho^j)$ with
$\gamma = \sum_{j=1}^n |\alpha_j| > 0$, any density matrix $\rho \in \mathbb{C}^{d \times d}$,
precision $\varepsilon > 0$, and failure probability $\delta \in (0, 1)$, running the QSF circuit
$M$ times with $M \ge \frac{2\gamma^2}{\varepsilon^2} \ln\frac{2}{\delta}$ (using $n M$ copies of
$\rho$) produces an estimator $\hat{f}_n(\rho)$ satisfying
$\mathbb{P}(|\hat{f}_n(\rho) - f_n(\rho)| \ge \varepsilon) \le \delta$. -/
theorem theorem_polynomial_transform_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hγ : 0 < coeffL1Norm α)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {M : ℕ}
    (hM : 2 * coeffL1Norm α ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤ M) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦
      qsfOutcomePMF hn α (fun j ↦ qsfAngle (α j)) hρ).toOuterMeasure
      {ω | ε ≤ |qsfSampleMean (coeffL1Norm α) ω - polyStateFn α ρ|} ≤
      ENNReal.ofReal δ := by
  have hmean :
      coeffL1Norm α * ∑ b : Bool,
        (qsfOutcomePMF hn α (fun j ↦ qsfAngle (α j)) hρ b).toReal * outcomeSign b =
      polyStateFn α ρ := by
    rw [sum_qsfOutcomePMF_mul_outcomeSign hn hγ hρ]
    exact mul_div_cancel₀ _ hγ.ne'
  rw [← hmean]
  exact qsf_hoeffding_bound _ hγ hε hδ hM

/-- **Theorem 1 (`\label{thm:polynomial_transform_general}`, $\mathcal{O}(n/\varepsilon^2)$ form for
bounded $\gamma$)**: For fixed $\gamma_{\max} > 0$ and $\delta \in (0, 1)$, there exists a constant
$C > 0$ independent of $n, d, \alpha, \rho, \varepsilon$ such that for every degree-$n$ polynomial
with $0 < \gamma \le \gamma_{\max}$ and every $\varepsilon \in (0, 1]$, the QSF algorithm achieves
error $< \varepsilon$ with probability $\ge 1 - \delta$ using at most $C n / \varepsilon^2$ copies
of $\rho$. -/
theorem theorem_polynomial_transform_general_bigO {γmax δ : ℝ} (hγmax : 0 < γmax)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
        {α : Fin n → ℝ}, 0 < coeffL1Norm α → coeffL1Norm α ≤ γmax →
        ∀ {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
        {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ M : ℕ,
          ((n * M : ℕ) : ℝ) ≤ C * (n : ℝ) / ε ^ 2 ∧
          (Cslib.Probability.PMF.pi fun _ : Fin M ↦
            qsfOutcomePMF hn α (fun j ↦ qsfAngle (α j)) hρ).toOuterMeasure
            {ω | ε ≤ |qsfSampleMean (coeffL1Norm α) ω - polyStateFn α ρ|} ≤
            ENNReal.ofReal δ := by
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  refine ⟨2 * γmax ^ 2 * Real.log (2 / δ) + 1, by positivity, ?_⟩
  intro ι _ _ n hn α hγ0 hγle ρ hρ ε hε0 hε1
  set M := Nat.ceil (2 * coeffL1Norm α ^ 2 / ε ^ 2 * Real.log (2 / δ))
  refine ⟨M, ?_, ?_⟩
  · have hM_lt : (M : ℝ) < 2 * coeffL1Norm α ^ 2 / ε ^ 2 * Real.log (2 / δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsq_le : coeffL1Norm α ^ 2 ≤ γmax ^ 2 := by nlinarith
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div (by positivity)).mpr hεsq
    have hM_le : (M : ℝ) ≤ (2 * γmax ^ 2 * Real.log (2 / δ) + 1) / ε ^ 2 := by
      have h2 : 2 * coeffL1Norm α ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤
          2 * γmax ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
        have : 2 * coeffL1Norm α ^ 2 * Real.log (2 / δ) ≤ 2 * γmax ^ 2 * Real.log (2 / δ) := by
          nlinarith
        have hdiv := div_le_div_of_nonneg_right this (show 0 ≤ ε ^ 2 by positivity)
        simpa only [mul_div_right_comm] using hdiv
      have hadd : (2 * γmax ^ 2 * Real.log (2 / δ) + 1) / ε ^ 2 =
          2 * γmax ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1 / ε ^ 2 := add_div _ _ _
      linarith
    rw [Nat.cast_mul]
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc
      (n : ℝ) * (M : ℝ) ≤ (n : ℝ) * ((2 * γmax ^ 2 * Real.log (2 / δ) + 1) / ε ^ 2) :=
        mul_le_mul_of_nonneg_left hM_le hn_nonneg
      _ = (2 * γmax ^ 2 * Real.log (2 / δ) + 1) * (n : ℝ) / ε ^ 2 := by ring
  · exact theorem_polynomial_transform_general hn hγ0 hρ hε0 hδ0 (Nat.le_ceil _)

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 1: a mixed qubit state
$\rho = \mathrm{diag}(3/4, 1/4)$, degree-$2$ polynomial $f_2(\rho) = \mathrm{Tr}(\rho) -
2\mathrm{Tr}(\rho^2) = -1/4$, $\varepsilon = 1/4$, $\delta = 1/10$. -/
theorem theorem_polynomial_transform_general_witness :
    ∃ (ρ : Matrix Bool Bool ℂ) (α : Fin 2 → ℝ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      0 < coeffL1Norm α ∧
      polyStateFn α ρ = -(1 / 4 : ℝ) ∧
      ∃ M : ℕ, 0 < M ∧
        (Cslib.Probability.PMF.pi fun _ : Fin M ↦
          qsfOutcomePMF (by omega : 0 < 2) α (fun j ↦ qsfAngle (α j)) hρ).toOuterMeasure
          {ω | (1 / 4 : ℝ) ≤ |qsfSampleMean (coeffL1Norm α) ω - polyStateFn α ρ|} ≤
          ENNReal.ofReal (1 / 10 : ℝ) := by
  let ρ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then (1 / 4 : ℂ) else (3 / 4 : ℂ)
  let α : Fin 2 → ℝ := ![1, -2]
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    { posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun b ↦ by
        cases b
        · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
        · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      trace_eq_one := by
        simp [ρ, Matrix.trace_diagonal]
        norm_num }
  have hγ : coeffL1Norm α = 3 := by
    simp [coeffL1Norm_eq_sum, α, Fin.sum_univ_two]
    norm_num
  have hγpos : 0 < coeffL1Norm α := by linarith
  have hf : polyStateFn α ρ = -(1 / 4 : ℝ) := by
    have hρ2 : ρ ^ 2 = Matrix.diagonal fun b ↦ if b then (1 / 16 : ℂ) else (9 / 16 : ℂ) := by
      rw [sq, Matrix.diagonal_mul_diagonal]
      congr 1; ext b; cases b <;> norm_num
    simp only [polyStateFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_add,
      pow_one, hρ.trace_eq_one, Complex.one_re, hρ2, Matrix.trace_diagonal, Fintype.sum_bool, α]
    norm_num
  set M := max 1 (Nat.ceil (2 * coeffL1Norm α ^ 2 / (1 / 4 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ))))
  refine ⟨ρ, α, hρ, hγpos, hf, M, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  exact theorem_polynomial_transform_general (by omega) hγpos hρ (by norm_num) (by norm_num)
    (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _)))

end HoeffdingAndTheorem1

end Papers.arxiv_2412_01696
