module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Escolà-Farràs, Léo Colisson Palais,
   Florian Speelman, "A quantum cloning game with applications to quantum position
   verification", arXiv:2410.22157, https://arxiv.org/abs/2410.22157, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2025.2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22157.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Permutations and Operator-Norm Bounds for Projectors

Formalizes the auxiliary permutation and operator-norm results in the Supplemental Material of
arXiv:2410.22157 (`main.tex:489-505`):

- Definition (`main.tex:489-490`): orthogonal permutations (`IsOrthogonalPerm`) and families of
  mutually orthogonal permutations (`MutuallyOrthogonalPerms`).
- Remark (`main.tex:499-501`): cyclic shifts on `Fin n` (`cyclicShiftPerm`) and XOR shifts on
  `Fin n → Bool` (`xorShiftPerm`) are mutually orthogonal permutation families.
- Lemma 10 (`\label{lem:sum_projectors}`, `main.tex:492-497`, Tomamichel et al. 2013 Lemma 2):
  `‖∑ i, P i‖ ≤ ∑ k, max_i ‖P i * P (π k i)‖` for orthogonal projectors `P i`.
- Lemma 12 (`\label{lem:norm_product}`, `main.tex:503-505`, Tomamichel et al. 2013 Lemma 1):
  - `norm_product_literal_false`: counterexample showing the literal `A * Aᴴ ≥ Bᴴ * B` hypothesis
    in `main.tex:504` does not imply `‖B * L‖ ≤ ‖A * L‖`.
  - `norm_product_le`: repaired theorem under `Bᴴ * B ≤ Aᴴ * A`.
  - `norm_mul_le_of_le_proj`: projector monotonicity `‖P * Q‖ ≤ ‖P' * Q'‖`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### Orthogonal permutations (Definition, `main.tex:489-490`, and Remark, `main.tex:499-501`) -/

/-- Two permutations `π, π'` of `α` are **orthogonal** (`main.tex:489-490`) if `π i ≠ π' i`
for every `i : α`. -/
def IsOrthogonalPerm {α : Type*} (π π' : Equiv.Perm α) : Prop :=
  ∀ i : α, π i ≠ π' i

/-- A family of permutations `{π_k}_{k : κ}` is **mutually orthogonal** if distinct indices yield
orthogonal permutations. -/
def MutuallyOrthogonalPerms {κ α : Type*} (π : κ → Equiv.Perm α) : Prop :=
  ∀ k k' : κ, k ≠ k' → IsOrthogonalPerm (π k) (π k')

/-- Cyclic shift permutation `i ↦ (i + k) mod n` on `Fin n` (`main.tex:499-501`). -/
def cyclicShiftPerm (n : ℕ) (k : Fin n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + k.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)⟩
  invFun i := ⟨(i.1 + (n - k.1)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)⟩
  left_inv i := by
    ext
    have hlt : i.1 < n := i.2
    have hkn : k.1 ≤ n := le_of_lt k.2
    dsimp only
    rw [Nat.mod_add_mod, show i.1 + k.1 + (n - k.1) = i.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt]
  right_inv i := by
    ext
    have hlt : i.1 < n := i.2
    have hkn : k.1 ≤ n := le_of_lt k.2
    dsimp only
    rw [Nat.mod_add_mod, show i.1 + (n - k.1) + k.1 = i.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt]

/-- The `n` cyclic shifts on `Fin n` form a mutually orthogonal family of permutations
(`main.tex:499-501`). -/
theorem mutuallyOrthogonalPerms_cyclicShiftPerm (n : ℕ) :
    MutuallyOrthogonalPerms (cyclicShiftPerm n) := by
  intro k k' hne i heq
  apply hne
  ext
  have hv : (i.1 + k.1) % n = (i.1 + k'.1) % n := by
    simpa only [cyclicShiftPerm, Equiv.coe_fn_mk] using congrArg Fin.val heq
  have hi : i.1 < n := i.2
  have hk : k.1 < n := k.2
  have hk' : k'.1 < n := k'.2
  by_cases h1 : i.1 + k.1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.1 + k'.1 < n
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    by_cases h2 : i.1 + k'.1 < n
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Bitwise XOR shift permutation `x ↦ x ⊕ k` on `Fin n → Bool` (`main.tex:573`). -/
def xorShiftPerm (n : ℕ) (k : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun x := fun i => xor (x i) (k i)
  invFun x := fun i => xor (x i) (k i)
  left_inv x := by ext i; dsimp only; cases x i <;> cases k i <;> rfl
  right_inv x := by ext i; dsimp only; cases x i <;> cases k i <;> rfl

@[simp]
theorem xorShiftPerm_apply (n : ℕ) (k x : Fin n → Bool) (i : Fin n) :
    xorShiftPerm n k x i = xor (x i) (k i) := by rfl

/-- The `2^n` bitwise XOR shifts on `Fin n → Bool` form a mutually orthogonal family of
permutations (`main.tex:573`). -/
theorem mutuallyOrthogonalPerms_xorShiftPerm (n : ℕ) :
    MutuallyOrthogonalPerms (xorShiftPerm n) := by
  intro k k' hne x heq
  apply hne
  ext i
  have hi := congrFun heq i
  simp only [xorShiftPerm, Equiv.coe_fn_mk] at hi
  cases hx : x i <;> cases hk : k i <;> cases hk' : k' i <;> simp_all

/-! ### Lemma 10: Sum-of-projectors operator norm bound -/

private theorem card_pair_bijection {ι : Type*} [Finite ι]
    (π : ι → Equiv.Perm ι) (hπ : MutuallyOrthogonalPerms π) :
    Function.Bijective (fun p : ι × ι => (p.2, π p.1 p.2)) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  have hi : i₁ = i₂ := (Prod.mk.inj h).1
  subst hi
  have hk : π k₁ i₁ = π k₂ i₁ := (Prod.mk.inj h).2
  by_contra hne
  have hkne : k₁ ≠ k₂ := fun hkk => hne (by subst hkk; rfl)
  exact hπ k₁ k₂ hkne i₁ hk

private theorem l2_opNorm_sum_proj_perm_le {ι H : Type*} [Fintype ι] [Nonempty ι]
    [Fintype H] [DecidableEq H]
    (P : ι → Matrix H H ℂ) (hP : ∀ i, IsOrthProj (P i)) (σ : Equiv.Perm ι) :
    ‖∑ i : ι, P i * P (σ i)‖ ≤
      ‖∑ i : ι, P i‖ * Finset.univ.sup' Finset.univ_nonempty (fun i => ‖P i * P (σ i)‖) := by
  let S : Matrix H H ℂ := ∑ i : ι, P i
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖P i * P (σ i)‖)
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun i => ‖P i * P (σ i)‖) (Finset.mem_univ (Classical.arbitrary ι)))
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg S) hM_nonneg) fun v => ?_
  have hbound : ∀ u : EuclideanSpace ℂ H,
      ‖inner ℂ u ((∑ i : ι, P i * P (σ i)).toEuclideanLin v)‖ ≤
        (‖S‖ * M) * ‖u‖ * ‖v‖ := by
    intro u
    have hinner : inner ℂ u ((∑ i : ι, P i * P (σ i)).toEuclideanLin v) =
        ∑ i : ι, inner ℂ ((P i).toEuclideanLin u)
          ((P i * P (σ i)).toEuclideanLin ((P (σ i)).toEuclideanLin v)) := by
      rw [map_sum, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : (P i * P (σ i)).toEuclideanLin v =
          (P i).toEuclideanLin ((P i * P (σ i)).toEuclideanLin ((P (σ i)).toEuclideanLin v)) := by
        rw [← toEuclideanLin_mul, ← toEuclideanLin_mul]
        have hmat : P i * (P i * P (σ i)) * P (σ i) = P i * P (σ i) := by
          calc
            P i * (P i * P (σ i)) * P (σ i)
                = (P i * P i) * (P (σ i) * P (σ i)) := by simp only [Matrix.mul_assoc]
            _ = P i * P (σ i) := by rw [(hP i).mul_self, (hP (σ i)).mul_self]
        rw [hmat]
      rw [hterm]
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (P i)
      rw [← LinearMap.adjoint_inner_left, ← hadj, (hP i).isHermitian.eq]
    rw [hinner]
    have hsq_proj : ∀ (i : ι) (x : EuclideanSpace ℂ H),
        ((‖(P i).toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x ((P i).toEuclideanLin x) := by
      intro i x
      calc
        ((‖(P i).toEuclideanLin x‖ ^ 2 : ℝ) : ℂ)
            = inner ℂ ((P i).toEuclideanLin x) ((P i).toEuclideanLin x) := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
        _ = inner ℂ x ((P i).toEuclideanLin x) := by
              have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (P i)
              rw [← LinearMap.adjoint_inner_right, ← hadj, (hP i).isHermitian.eq,
                ← toEuclideanLin_mul, (hP i).mul_self]
    have hsum_x : ∀ x : EuclideanSpace ℂ H,
        ∑ i : ι, ‖(P i).toEuclideanLin x‖ ^ 2 ≤ ‖S‖ * ‖x‖ ^ 2 := by
      intro x
      have hc : ((∑ i : ι, ‖(P i).toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ x (S.toEuclideanLin x) := by
        rw [Complex.ofReal_sum]
        simp_rw [hsq_proj]
        rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum]
      have hre : ∑ i : ι, ‖(P i).toEuclideanLin x‖ ^ 2 = (inner ℂ x (S.toEuclideanLin x)).re := by
        have h := congrArg Complex.re hc
        rwa [Complex.ofReal_re] at h
      rw [hre]
      exact (Complex.re_le_norm _).trans (norm_inner_toEuclideanLin_le S x)
    have hsum_u : ∑ i : ι, ‖(P i).toEuclideanLin u‖ ^ 2 ≤ ‖S‖ * ‖u‖ ^ 2 := hsum_x u
    have hsum_v : ∑ i : ι, ‖(P (σ i)).toEuclideanLin v‖ ^ 2 ≤ ‖S‖ * ‖v‖ ^ 2 := by
      have hbij : ∑ i : ι, ‖(P (σ i)).toEuclideanLin v‖ ^ 2 =
          ∑ j : ι, ‖(P j).toEuclideanLin v‖ ^ 2 :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      rw [hbij]
      exact hsum_x v
    calc
      ‖∑ i : ι, inner ℂ ((P i).toEuclideanLin u)
          ((P i * P (σ i)).toEuclideanLin ((P (σ i)).toEuclideanLin v))‖
          ≤ ∑ i : ι, ‖inner ℂ ((P i).toEuclideanLin u)
              ((P i * P (σ i)).toEuclideanLin ((P (σ i)).toEuclideanLin v))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i : ι, ‖(P i).toEuclideanLin u‖ *
            (‖P i * P (σ i)‖ * ‖(P (σ i)).toEuclideanLin v‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine (norm_inner_le_norm _ _).trans ?_
            gcongr
            have hle := (Matrix.toEuclideanCLM (n := H) (𝕜 := ℂ) (P i * P (σ i))).le_opNorm
              ((P (σ i)).toEuclideanLin v)
            rwa [Matrix.l2_opNorm_toEuclideanCLM] at hle
      _ ≤ ∑ i : ι, M * (‖(P i).toEuclideanLin u‖ * ‖(P (σ i)).toEuclideanLin v‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle : ‖P i * P (σ i)‖ ≤ M :=
              Finset.le_sup' (f := fun j => ‖P j * P (σ j)‖) (Finset.mem_univ i)
            have h1 := mul_le_mul_of_nonneg_right hle (norm_nonneg ((P (σ i)).toEuclideanLin v))
            have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg ((P i).toEuclideanLin u))
            linarith
      _ = M * ∑ i : ι, ‖(P i).toEuclideanLin u‖ * ‖(P (σ i)).toEuclideanLin v‖ :=
            (Finset.mul_sum ..).symm
      _ ≤ M * (Real.sqrt (∑ i : ι, ‖(P i).toEuclideanLin u‖ ^ 2) *
            Real.sqrt (∑ i : ι, ‖(P (σ i)).toEuclideanLin v‖ ^ 2)) := by
            gcongr
            exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ ≤ M * (Real.sqrt (‖S‖ * ‖u‖ ^ 2) * Real.sqrt (‖S‖ * ‖v‖ ^ 2)) := by
            gcongr
      _ = (‖S‖ * M) * ‖u‖ * ‖v‖ := by
            rw [Real.sqrt_mul (norm_nonneg S), Real.sqrt_mul (norm_nonneg S),
              Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]
            calc
              M * (Real.sqrt ‖S‖ * ‖u‖ * (Real.sqrt ‖S‖ * ‖v‖))
                  = (Real.sqrt ‖S‖ * Real.sqrt ‖S‖) * M * ‖u‖ * ‖v‖ := by ring
              _ = (‖S‖ * M) * ‖u‖ * ‖v‖ := by rw [Real.mul_self_sqrt (norm_nonneg S)]
  let w := ((∑ i : ι, P i * P (σ i)).toEuclideanLin) v
  by_cases hw : w = 0
  · change ‖w‖ ≤ ‖S‖ * M * ‖v‖
    rw [hw, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg S) hM_nonneg) (norm_nonneg v)
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hself := hbound w
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg w)] at hself
    change ‖w‖ ≤ ‖S‖ * M * ‖v‖
    nlinarith

/-- **Lemma 10 (`\label{lem:sum_projectors}`, `main.tex:492-497`, Tomamichel et al. 2013 Lemma 2)**:
for any family of orthogonal projectors `{P i}_{i : ι}` on a finite-dimensional Hilbert space and
any family of mutually orthogonal permutations `{π k}_{k : ι}`,
`‖∑ i, P i‖ ≤ ∑ k, max_i ‖P i * P (π k i)‖`. -/
theorem norm_sum_orthProj_le {ι H : Type*} [Fintype ι] [Nonempty ι]
    [Fintype H] [DecidableEq H]
    (P : ι → Matrix H H ℂ) (hP : ∀ i, IsOrthProj (P i))
    (π : ι → Equiv.Perm ι) (hπ : MutuallyOrthogonalPerms π) :
    ‖∑ i : ι, P i‖ ≤
      ∑ k : ι, Finset.univ.sup' Finset.univ_nonempty (fun i => ‖P i * P (π k i)‖) := by
  let S : Matrix H H ℂ := ∑ i : ι, P i
  let R : ℝ := ∑ k : ι, Finset.univ.sup' Finset.univ_nonempty (fun i => ‖P i * P (π k i)‖)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k _ => le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun i => ‖P i * P (π k i)‖) (Finset.mem_univ (Classical.arbitrary ι)))
  by_cases hS0 : ‖S‖ = 0
  · rw [hS0]; exact hR_nonneg
  · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)
    have hSherm : S.IsHermitian := isHermitian_sum _ _ fun i _ => (hP i).isHermitian
    have hSsq : S * S = ∑ k : ι, ∑ i : ι, P i * P (π k i) := by
      have h1 : S * S = ∑ p : ι × ι, P p.1 * P p.2 := by
        dsimp only [S]
        rw [Matrix.sum_mul]
        simp_rw [Matrix.mul_sum]
        exact (Fintype.sum_prod_type (fun p : ι × ι => P p.1 * P p.2)).symm
      rw [h1, ← Fintype.sum_prod_type (f := fun p : ι × ι => P p.2 * P (π p.1 p.2))]
      let e : ι × ι ≃ ι × ι := Equiv.ofBijective _ (card_pair_bijection π hπ)
      exact (Fintype.sum_equiv e (fun p => P p.2 * P (π p.1 p.2))
        (fun q => P q.1 * P q.2) fun _ => rfl).symm
    have hnorm_sq : ‖S‖ * ‖S‖ ≤ ‖S‖ * R := by
      calc
        ‖S‖ * ‖S‖ = ‖Sᴴ * S‖ := (Matrix.l2_opNorm_conjTranspose_mul_self S).symm
        _ = ‖S * S‖ := by rw [hSherm.eq]
        _ = ‖∑ k : ι, ∑ i : ι, P i * P (π k i)‖ := by rw [hSsq]
        _ ≤ ∑ k : ι, ‖∑ i : ι, P i * P (π k i)‖ := norm_sum_le _ _
        _ ≤ ∑ k : ι, ‖S‖ * Finset.univ.sup' Finset.univ_nonempty
              (fun i => ‖P i * P (π k i)‖) :=
            Finset.sum_le_sum fun k _ => l2_opNorm_sum_proj_perm_le P hP (π k)
        _ = ‖S‖ * R := (Finset.mul_sum ..).symm
    nlinarith

/-- Specialization of `norm_sum_orthProj_le` to `Fin n` (`0 < n`), matching
`\label{lem:sum_projectors}` (`main.tex:492-497`). -/
theorem norm_sum_orthProj_fin_le {n : ℕ} (hn : 0 < n) {H : Type*} [Fintype H] [DecidableEq H]
    (P : Fin n → Matrix H H ℂ) (hP : ∀ i, IsOrthProj (P i))
    (π : Fin n → Equiv.Perm (Fin n)) (hπ : MutuallyOrthogonalPerms π) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ‖∑ i : Fin n, P i‖ ≤
      ∑ k : Fin n, Finset.univ.sup' Finset.univ_nonempty (fun i => ‖P i * P (π k i)‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact norm_sum_orthProj_le P hP π hπ

/-! ### Lemma 12: Norm monotonicity (`\label{lem:norm_product}`, `main.tex:503-505`) -/

/-- **Counterexample to the literal hypothesis in `main.tex:504`**:
the printed condition `A * Aᴴ ≥ Bᴴ * B` (in place of `Aᴴ * A ≥ Bᴴ * B`) does not imply
`‖A * L‖ ≥ ‖B * L‖`. Taking `A = E₀₁`, `B = E₀₀`, `L = E₀₀` on `ℂ²` gives `A * Aᴴ = E₀₀ = Bᴴ * B`
yet `‖A * L‖ = 0 < 1 = ‖B * L‖`. -/
theorem norm_product_literal_false :
    ∃ (A B L : Matrix (Fin 2) (Fin 2) ℂ),
      Bᴴ * B ≤ A * Aᴴ ∧ ‖A * L‖ < ‖B * L‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  refine ⟨A, B, L, ?_, ?_⟩
  · have hAA : A * Aᴴ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      simp [A]
    have hBB : Bᴴ * B = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      simp [B]
    rw [hAA, hBB]
  · have hAL : A * L = 0 := by
      simp [A, L]
    have hBL : B * L = B := by
      simp [B, L]
    have hBproj : IsOrthProj B := by
      refine ⟨?_, ?_⟩
      · change Bᴴ = B; simp [B]
      · simp [B]
    have hBne : B ≠ 0 := by
      intro h
      have h00 := congrFun (congrFun h 0) 0
      simp [B] at h00
    rw [hAL, norm_zero, hBL, hBproj.l2_opNorm_eq_one hBne]
    norm_num

/-- **Repaired Lemma 12 (`\label{lem:norm_product}`, `main.tex:503-505`, Tomamichel et al. 2013
Lemma 1)**: if `A, B, L : Matrix H H ℂ` satisfy `Bᴴ * B ≤ Aᴴ * A` in the Loewner order, then
`‖B * L‖ ≤ ‖A * L‖`. -/
theorem norm_product_le {H : Type*} [Fintype H] [DecidableEq H]
    {A B L : Matrix H H ℂ} (h : Bᴴ * B ≤ Aᴴ * A) :
    ‖B * L‖ ≤ ‖A * L‖ := by
  rw [Matrix.l2_opNorm_def (B * L)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A * L)) fun v => ?_
  let w : EuclideanSpace ℂ H := L.toEuclideanLin v
  have hdiff : (Aᴴ * A - Bᴴ * B).PosSemidef := Matrix.le_iff.mp h
  have hinner_nonneg : 0 ≤ (inner ℂ w ((Aᴴ * A - Bᴴ * B).toEuclideanLin w)).re := by
    rw [← trace_mul_pureState]
    exact (Complex.le_def.mp
      (Matrix.PosSemidef.trace_mul_nonneg hdiff (posSemidef_pureState w))).1
  have hnorm_B : ((‖B.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w ((Bᴴ * B).toEuclideanLin w) := by
    calc
      ((‖B.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ)
          = inner ℂ (B.toEuclideanLin w) (B.toEuclideanLin w) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      _ = inner ℂ w ((Bᴴ * B).toEuclideanLin w) := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              ← toEuclideanLin_mul]
  have hnorm_A : ((‖A.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w ((Aᴴ * A).toEuclideanLin w) := by
    calc
      ((‖A.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ)
          = inner ℂ (A.toEuclideanLin w) (A.toEuclideanLin w) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      _ = inner ℂ w ((Aᴴ * A).toEuclideanLin w) := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              ← toEuclideanLin_mul]
  have hsub : (inner ℂ w ((Aᴴ * A - Bᴴ * B).toEuclideanLin w)).re =
      ‖A.toEuclideanLin w‖ ^ 2 - ‖B.toEuclideanLin w‖ ^ 2 := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, ← hnorm_A, ← hnorm_B,
      Complex.ofReal_re, Complex.ofReal_re]
  have hle_sq : ‖(B * L).toEuclideanLin v‖ ^ 2 ≤ ‖(A * L).toEuclideanLin v‖ ^ 2 := by
    have hBL : (B * L).toEuclideanLin v = B.toEuclideanLin w := toEuclideanLin_mul B L v
    have hAL : (A * L).toEuclideanLin v = A.toEuclideanLin w := toEuclideanLin_mul A L v
    rw [hBL, hAL]
    linarith
  have hle_norm : ‖(B * L).toEuclideanLin v‖ ≤ ‖(A * L).toEuclideanLin v‖ := by
    nlinarith [norm_nonneg ((B * L).toEuclideanLin v), norm_nonneg ((A * L).toEuclideanLin v)]
  have hAL_le : ‖(A * L).toEuclideanLin v‖ ≤ ‖A * L‖ * ‖v‖ := by
    have h1 := (Matrix.toEuclideanCLM (n := H) (𝕜 := ℂ) (A * L)).le_opNorm v
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at h1
  exact hle_norm.trans hAL_le

/-- Double-sided projector monotonicity used in `main.tex:542-544`: if `P, P', Q, Q'` are orthogonal
projectors with `P ≤ P'` and `Q ≤ Q'`, then `‖P * Q‖ ≤ ‖P' * Q'‖`. -/
theorem norm_mul_le_of_le_proj {H : Type*} [Fintype H] [DecidableEq H]
    {P P' Q Q' : Matrix H H ℂ}
    (hP : IsOrthProj P) (hP' : IsOrthProj P') (hQ : IsOrthProj Q) (hQ' : IsOrthProj Q')
    (hPP' : P ≤ P') (hQQ' : Q ≤ Q') :
    ‖P * Q‖ ≤ ‖P' * Q'‖ := by
  have h1 : ‖P * Q‖ ≤ ‖P' * Q‖ := by
    refine norm_product_le ?_
    rwa [hP.isHermitian.eq, hP.mul_self, hP'.isHermitian.eq, hP'.mul_self]
  have h2 : ‖P' * Q‖ ≤ ‖P' * Q'‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose (P' * Q), ← Matrix.l2_opNorm_conjTranspose (P' * Q'),
      conjTranspose_mul, conjTranspose_mul, hP'.isHermitian.eq, hQ.isHermitian.eq,
      hQ'.isHermitian.eq]
    refine norm_product_le ?_
    rwa [hQ.isHermitian.eq, hQ.mul_self, hQ'.isHermitian.eq, hQ'.mul_self]
  exact h1.trans h2

end Papers.arxiv_2410_22157
