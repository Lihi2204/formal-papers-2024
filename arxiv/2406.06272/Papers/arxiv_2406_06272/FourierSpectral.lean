module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.GridOperators

import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Three-Dimensional Discrete Fourier Transform and Laplacian Spectral Theory

Formalizes the 3D discrete Fourier expansion, inversion, Parseval–Plancherel identities,
eigenvalues $\lambda_{\ell,m,n}$ and $\Lambda_{\ell,m,n}$, and Fourier diagonalization of
$\Delta_h$ and $\Delta_h^2$ from Section 2.3 and Appendix A of Xiao Li, Zhonghua Qiao, Cheng Wang,
and Nan Zheng, *Global-in-time energy stability analysis for the exponential time differencing
Runge--Kutta scheme for the phase field crystal equation* (`arXiv:2406.06272`), built directly on
`ZMod.dft` and `Matrix.periodicLaplacianEig`.

## Main declarations

* `Papers.arxiv_2406_06272.dft3D`, `Papers.arxiv_2406_06272.idft3D`,
  `Papers.arxiv_2406_06272.idft3D_dft3D`, `Papers.arxiv_2406_06272.dft3D_idft3D`,
  `Papers.arxiv_2406_06272.innerH_eq_sum_dft3D`,
  `Papers.arxiv_2406_06272.norm2H_sq_eq_sum_dft3D`,
  `Papers.arxiv_2406_06272.dft3D_zero_eq_meanH`,
  `Papers.arxiv_2406_06272.dft3D_ofReal_neg`: 3D discrete Fourier transform, exact inversion,
  Parseval identities, zero-mode mean identity, and conjugate symmetry.
* `Papers.arxiv_2406_06272.lapEig3D`, `Papers.arxiv_2406_06272.stabEig3D`,
  `Papers.arxiv_2406_06272.lapEig3D_eq_periodicLaplacianEig`,
  `Papers.arxiv_2406_06272.dft3D_lapH`, `Papers.arxiv_2406_06272.dft3D_lapH2`,
  `Papers.arxiv_2406_06272.gradNorm2H_sq_eq_sum_dft3D`,
  `Papers.arxiv_2406_06272.lapH_norm2H_sq_eq_sum_dft3D`,
  `Papers.arxiv_2406_06272.gradNorm2H_lapH_sq_eq_sum_dft3D`,
  `Papers.arxiv_2406_06272.lapH2_norm2H_sq_eq_sum_dft3D`,
  `Papers.arxiv_2406_06272.gradNorm2H_lapH2_sq_eq_sum_dft3D`: eigenvalues and Fourier
  symbols of discrete differential operators.

## Source correspondence

* `draft1.tex` (Section 2.3 & Appendix A):
  * `\eqref{Fourier-1}`: `dft3D`, `idft3D`.
  * Equations (2.13)–(2.14): `lapEig3D`, `stabEig3D`.
  * Equations (A.4)–(A.9): `dft3D_lapH`, `dft3D_lapH2`, `lapH_norm2H_sq_eq_sum_dft3D`,
    `gradNorm2H_lapH2_sq_eq_sum_dft3D`, `gradNorm2H_lapH_sq_eq_sum_dft3D`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

/-! ### 1. Three-Dimensional Discrete Fourier Transform and Parseval Identities -/

section DiscreteFourier3D

/-- Normalized 3D discrete Fourier transform $\hat{f}_{\ell,m,n}$ matching
$f_{i,j,k} = \sum_{\ell,m,n} \hat{f}_{\ell,m,n} e^{2\pi i(\ell i + m j + n k)/N}$. -/
noncomputable def dft3D (N : ℕ) [NeZero N] (f : GridFunC N) (k : GridIdx N) : ℂ :=
  ((N : ℂ) ^ 3)⁻¹ *
    ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
      f (i, j, l)) k.2.2) k.2.1) k.1

/-- Inverse 3D discrete Fourier transform reconstructing $f_{i,j,k}$ from $\hat{f}_{\ell,m,n}$. -/
noncomputable def idft3D (N : ℕ) [NeZero N] (fhat : GridIdx N → ℂ) (p : GridIdx N) : ℂ :=
  (N : ℂ) ^ 3 *
    ZMod.dft.symm (fun ℓ : ZMod N ↦ ZMod.dft.symm (fun m : ZMod N ↦ ZMod.dft.symm (fun n : ZMod N ↦
      fhat (ℓ, m, n)) p.2.2) p.2.1) p.1

lemma idft3D_def (N : ℕ) [NeZero N] (fhat : GridIdx N → ℂ) (p : GridIdx N) :
    idft3D N fhat p =
      (N : ℂ) ^ 3 *
        ZMod.dft.symm (fun ℓ : ZMod N ↦ ZMod.dft.symm (fun m : ZMod N ↦ ZMod.dft.symm
          (fun n : ZMod N ↦ fhat (ℓ, m, n)) p.2.2) p.2.1) p.1 := rfl

private lemma natCast_cube_ne_zero (N : ℕ) [NeZero N] : ((N : ℂ) ^ 3) ≠ 0 :=
  pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))

private lemma natCast_cube_real_ne_zero (N : ℕ) [NeZero N] : ((N : ℝ) ^ 3) ≠ 0 :=
  pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))

variable {N : ℕ} [NeZero N]

lemma star_stdAddChar (z : ZMod N) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have hz : z = ((z.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [hz, ZMod.stdAddChar_coe]
  conv_rhs => rw [hz, ← Int.cast_neg, ZMod.stdAddChar_coe]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I,
    ← Complex.star_def, star_natCast, star_intCast, Int.cast_neg]
  ring

private lemma sum3_swap {α β γ : Type*} {M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (F : α → β → γ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, F a b c) = ∑ c : γ, ∑ b : β, ∑ a : α, F a b c := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset γ))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset γ))]

private lemma zmod_dft_swap (F : ZMod N → ZMod N → ℂ) (k₁ k₂ : ZMod N) :
    ZMod.dft (fun i ↦ ZMod.dft (fun j ↦ F i j) k₂) k₁ =
      ZMod.dft (fun j ↦ ZMod.dft (fun i ↦ F i j) k₁) k₂ := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma zmod_invDFT_swap (F : ZMod N → ZMod N → ℂ) (p₁ p₂ : ZMod N) :
    ZMod.dft.symm (fun k₁ ↦ ZMod.dft.symm (fun k₂ ↦ F k₁ k₂) p₂) p₁ =
      ZMod.dft.symm (fun k₂ ↦ ZMod.dft.symm (fun k₁ ↦ F k₁ k₂) p₁) p₂ := by
  simp only [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

/-- Linearity of `dft3D` under addition. -/
theorem dft3D_add (a b : GridFunC N) (k : GridIdx N) :
    dft3D N (a + b) k = dft3D N a k + dft3D N b k := by
  obtain ⟨ℓ, m, n⟩ := k
  simp only [dft3D, Pi.add_apply]
  have h1 : ∀ i j : ZMod N,
      ZMod.dft (fun l : ZMod N ↦ a (i, j, l) + b (i, j, l)) n =
        ZMod.dft (fun l ↦ a (i, j, l)) n + ZMod.dft (fun l ↦ b (i, j, l)) n := fun i j ↦ by
    have hf : (fun l : ZMod N ↦ a (i, j, l) + b (i, j, l)) =
        (fun l ↦ a (i, j, l)) + fun l ↦ b (i, j, l) := rfl
    rw [hf, ZMod.dft.map_add, Pi.add_apply]
  simp_rw [h1]
  have h2 : ∀ i : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l ↦ a (i, j, l)) n +
          ZMod.dft (fun l ↦ b (i, j, l)) n) m =
        ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) m +
          ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ b (i, j, l)) n) m := fun i ↦ by
    have hf : (fun j : ZMod N ↦ ZMod.dft (fun l ↦ a (i, j, l)) n +
        ZMod.dft (fun l ↦ b (i, j, l)) n) =
        (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) +
          fun j ↦ ZMod.dft (fun l ↦ b (i, j, l)) n := rfl
    rw [hf, ZMod.dft.map_add, Pi.add_apply]
  simp_rw [h2]
  have h3 : (fun i : ZMod N ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) m +
      ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ b (i, j, l)) n) m) =
      (fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) m) +
        fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ b (i, j, l)) n) m := rfl
  rw [h3, ZMod.dft.map_add, Pi.add_apply]
  ring

/-- Linearity of `dft3D` under complex scalar multiplication. -/
theorem dft3D_smul (c : ℂ) (a : GridFunC N) (k : GridIdx N) :
    dft3D N (c • a) k = c * dft3D N a k := by
  obtain ⟨ℓ, m, n⟩ := k
  simp only [dft3D, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ i j : ZMod N,
      ZMod.dft (fun l : ZMod N ↦ c * a (i, j, l)) n =
        c * ZMod.dft (fun l ↦ a (i, j, l)) n := fun i j ↦ by
    have hf : (fun l : ZMod N ↦ c * a (i, j, l)) = c • fun l ↦ a (i, j, l) := rfl
    rw [hf, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h1]
  have h2 : ∀ i : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ c * ZMod.dft (fun l ↦ a (i, j, l)) n) m =
        c * ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) m := fun i ↦ by
    have hf : (fun j : ZMod N ↦ c * ZMod.dft (fun l ↦ a (i, j, l)) n) =
        c • fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n := rfl
    rw [hf, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h2]
  have h3 : (fun i : ZMod N ↦ c * ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) m) =
      c • fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ a (i, j, l)) n) m := rfl
  rw [h3, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linearity of `idft3D` under addition. -/
theorem idft3D_add (a b : GridIdx N → ℂ) (p : GridIdx N) :
    idft3D N (a + b) p = idft3D N a p + idft3D N b p := by
  obtain ⟨i, j, l⟩ := p
  simp only [idft3D, Pi.add_apply]
  have h1 : ∀ ℓ m : ZMod N,
      ZMod.dft.symm (fun n : ZMod N ↦ a (ℓ, m, n) + b (ℓ, m, n)) l =
        ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l +
          ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l := fun ℓ m ↦ by
    have hf : (fun n : ZMod N ↦ a (ℓ, m, n) + b (ℓ, m, n)) =
        (fun n ↦ a (ℓ, m, n)) + fun n ↦ b (ℓ, m, n) := rfl
    rw [hf, ZMod.dft.symm.map_add, Pi.add_apply]
  simp_rw [h1]
  have h2 : ∀ ℓ : ZMod N,
      ZMod.dft.symm (fun m : ZMod N ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l +
          ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l) j =
        ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j +
          ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l) j := fun ℓ ↦ by
    have hf : (fun m : ZMod N ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l +
        ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l) =
        (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) +
          fun m ↦ ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l := rfl
    rw [hf, ZMod.dft.symm.map_add, Pi.add_apply]
  simp_rw [h2]
  have h3 : (fun ℓ : ZMod N ↦ ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j +
      ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l) j) =
      (fun ℓ ↦ ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j) +
        fun ℓ ↦ ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ b (ℓ, m, n)) l) j := rfl
  rw [h3, ZMod.dft.symm.map_add, Pi.add_apply]
  ring

/-- Linearity of `idft3D` under complex scalar multiplication. -/
theorem idft3D_smul (c : ℂ) (a : GridIdx N → ℂ) (p : GridIdx N) :
    idft3D N (c • a) p = c * idft3D N a p := by
  obtain ⟨i, j, l⟩ := p
  simp only [idft3D, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ ℓ m : ZMod N,
      ZMod.dft.symm (fun n : ZMod N ↦ c * a (ℓ, m, n)) l =
        c * ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l := fun ℓ m ↦ by
    have hf : (fun n : ZMod N ↦ c * a (ℓ, m, n)) = c • fun n ↦ a (ℓ, m, n) := rfl
    rw [hf, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h1]
  have h2 : ∀ ℓ : ZMod N,
      ZMod.dft.symm (fun m : ZMod N ↦ c * ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j =
        c * ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j := fun ℓ ↦ by
    have hf : (fun m : ZMod N ↦ c * ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) =
        c • fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l := rfl
    rw [hf, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h2]
  have h3 : (fun ℓ : ZMod N ↦ c * ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j) =
      c • fun ℓ ↦ ZMod.dft.symm (fun m ↦ ZMod.dft.symm (fun n ↦ a (ℓ, m, n)) l) j := rfl
  rw [h3, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact 3D Fourier inversion `idft3D N (dft3D N f) = f`. -/
theorem idft3D_dft3D (f : GridFunC N) : idft3D N (dft3D N f) = f := by
  ext ⟨i, j, l⟩
  have hN : (N : ℂ) ^ 3 ≠ 0 := natCast_cube_ne_zero N
  simp only [idft3D, dft3D]
  have step1 : ∀ ℓ m : ZMod N,
      ZMod.dft.symm (fun n : ZMod N ↦ ((N : ℂ) ^ 3)⁻¹ *
        ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ ZMod.dft (fun l' ↦ f (i', j', l')) n) m) ℓ) l =
      ((N : ℂ) ^ 3)⁻¹ * ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ f (i', j', l)) m) ℓ := by
    intro ℓ m
    have hsmul : (fun n : ZMod N ↦ ((N : ℂ) ^ 3)⁻¹ *
        ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ ZMod.dft (fun l' ↦ f (i', j', l')) n) m) ℓ) =
        ((N : ℂ) ^ 3)⁻¹ • fun n ↦
          ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ ZMod.dft (fun l' ↦ f (i', j', l')) n) m) ℓ := rfl
    have hcomm : (fun n : ZMod N ↦
        ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ ZMod.dft (fun l' ↦ f (i', j', l')) n) m) ℓ) =
        ZMod.dft (fun l' : ZMod N ↦
          ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ f (i', j', l')) m) ℓ) := by
      ext n
      have hinner : (fun i' : ZMod N ↦ ZMod.dft (fun j' ↦ ZMod.dft (fun l' ↦ f (i', j', l')) n) m) =
          fun i' ↦ ZMod.dft (fun l' ↦ ZMod.dft (fun j' ↦ f (i', j', l')) m) n :=
        funext fun i' ↦ zmod_dft_swap (fun j' l' ↦ f (i', j', l')) m n
      rw [hinner, zmod_dft_swap (fun i' l' ↦ ZMod.dft (fun j' ↦ f (i', j', l')) m) ℓ n]
    rw [hsmul, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, hcomm,
      ZMod.dft.symm_apply_apply]
  simp_rw [step1]
  have step2 : ∀ ℓ : ZMod N,
      ZMod.dft.symm (fun m : ZMod N ↦ ((N : ℂ) ^ 3)⁻¹ *
        ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ f (i', j', l)) m) ℓ) j =
      ((N : ℂ) ^ 3)⁻¹ * ZMod.dft (fun i' ↦ f (i', j, l)) ℓ := by
    intro ℓ
    have hsmul : (fun m : ZMod N ↦ ((N : ℂ) ^ 3)⁻¹ *
        ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ f (i', j', l)) m) ℓ) =
        ((N : ℂ) ^ 3)⁻¹ • fun m ↦ ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ f (i', j', l)) m) ℓ := rfl
    have hcomm : (fun m : ZMod N ↦ ZMod.dft (fun i' ↦ ZMod.dft (fun j' ↦ f (i', j', l)) m) ℓ) =
        ZMod.dft (fun j' : ZMod N ↦ ZMod.dft (fun i' ↦ f (i', j', l)) ℓ) :=
      funext fun m ↦ zmod_dft_swap (fun i' j' ↦ f (i', j', l)) ℓ m
    rw [hsmul, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, hcomm,
      ZMod.dft.symm_apply_apply]
  simp_rw [step2]
  have hsmul3 : (fun ℓ : ZMod N ↦ ((N : ℂ) ^ 3)⁻¹ * ZMod.dft (fun i' ↦ f (i', j, l)) ℓ) =
      ((N : ℂ) ^ 3)⁻¹ • ZMod.dft (fun i' ↦ f (i', j, l)) := rfl
  rw [hsmul3, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.symm_apply_apply,
    mul_inv_cancel_left₀ hN]

/-- Exact 3D Fourier inversion `dft3D N (idft3D N fhat) = fhat`. -/
theorem dft3D_idft3D (fhat : GridIdx N → ℂ) : dft3D N (idft3D N fhat) = fhat := by
  ext ⟨ℓ, m, n⟩
  have hN : (N : ℂ) ^ 3 ≠ 0 := natCast_cube_ne_zero N
  simp only [dft3D, idft3D]
  have step1 : ∀ i j : ZMod N,
      ZMod.dft (fun l : ZMod N ↦ (N : ℂ) ^ 3 *
        ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦ ZMod.dft.symm (fun n' ↦
          fhat (ℓ', m', n')) l) j) i) n =
      (N : ℂ) ^ 3 * ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦
        fhat (ℓ', m', n)) j) i := by
    intro i j
    have hsmul : (fun l : ZMod N ↦ (N : ℂ) ^ 3 *
        ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦ ZMod.dft.symm (fun n' ↦
          fhat (ℓ', m', n')) l) j) i) =
        (N : ℂ) ^ 3 • fun l ↦ ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦
          ZMod.dft.symm (fun n' ↦ fhat (ℓ', m', n')) l) j) i := rfl
    have hcomm : (fun l : ZMod N ↦ ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦
        ZMod.dft.symm (fun n' ↦ fhat (ℓ', m', n')) l) j) i) =
        ZMod.dft.symm (fun n' : ZMod N ↦ ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦
          fhat (ℓ', m', n')) j) i) := by
      ext l
      have hinner : (fun ℓ' : ZMod N ↦ ZMod.dft.symm (fun m' ↦ ZMod.dft.symm (fun n' ↦
          fhat (ℓ', m', n')) l) j) =
          fun ℓ' ↦ ZMod.dft.symm (fun n' ↦ ZMod.dft.symm (fun m' ↦ fhat (ℓ', m', n')) j) l :=
        funext fun ℓ' ↦ zmod_invDFT_swap (fun m' n' ↦ fhat (ℓ', m', n')) j l
      rw [hinner, zmod_invDFT_swap (fun ℓ' n' ↦ ZMod.dft.symm (fun m' ↦ fhat (ℓ', m', n')) j) i l]
    rw [hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, hcomm, ZMod.dft.apply_symm_apply]
  simp_rw [step1]
  have step2 : ∀ i : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ (N : ℂ) ^ 3 *
        ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦ fhat (ℓ', m', n)) j) i) m =
      (N : ℂ) ^ 3 * ZMod.dft.symm (fun ℓ' ↦ fhat (ℓ', m, n)) i := by
    intro i
    have hsmul : (fun j : ZMod N ↦ (N : ℂ) ^ 3 *
        ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦ fhat (ℓ', m', n)) j) i) =
        (N : ℂ) ^ 3 • fun j ↦
          ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦ fhat (ℓ', m', n)) j) i := rfl
    have hcomm : (fun j : ZMod N ↦
        ZMod.dft.symm (fun ℓ' ↦ ZMod.dft.symm (fun m' ↦ fhat (ℓ', m', n)) j) i) =
        ZMod.dft.symm (fun m' : ZMod N ↦ ZMod.dft.symm (fun ℓ' ↦ fhat (ℓ', m', n)) i) :=
      funext fun j ↦ zmod_invDFT_swap (fun ℓ' m' ↦ fhat (ℓ', m', n)) i j
    rw [hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, hcomm, ZMod.dft.apply_symm_apply]
  simp_rw [step2]
  have hsmul3 : (fun i : ZMod N ↦ (N : ℂ) ^ 3 * ZMod.dft.symm (fun ℓ' ↦ fhat (ℓ', m, n)) i) =
      (N : ℂ) ^ 3 • ZMod.dft.symm (fun ℓ' ↦ fhat (ℓ', m, n)) := rfl
  rw [hsmul3, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.apply_symm_apply,
    inv_mul_cancel_left₀ hN]

private lemma sum_zmod_dft_mul_star_eq (a b : ZMod N → ℂ) :
    ∑ k : ZMod N, ZMod.dft a k * star (ZMod.dft b k) =
      (N : ℂ) * ∑ j : ZMod N, a j * star (b j) := by
  simpa only [RCLike.inner_apply, starRingEnd_apply] using ZMod.sum_inner_dft_eq b a

private lemma sum_inner_dft3D_step1 (f g : GridFunC N) (m n : ZMod N) :
    ∑ ℓ : ZMod N, dft3D N f (ℓ, m, n) * star (dft3D N g (ℓ, m, n)) =
      (((N : ℂ) ^ 3)⁻¹ * ((N : ℂ) ^ 3)⁻¹) * (N : ℂ) *
        ∑ i : ZMod N,
          ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ f (i, j, l)) n) m *
            star (ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ g (i, j, l)) n) m) := by
  have hstar_inv : star (((N : ℂ) ^ 3)⁻¹) = ((N : ℂ) ^ 3)⁻¹ := by simp
  simp only [dft3D, star_mul, hstar_inv]
  have hmul : ∑ ℓ : ZMod N,
      (((N : ℂ) ^ 3)⁻¹ *
        ZMod.dft (fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ f (i, j, l)) n) m) ℓ) *
      (star (ZMod.dft (fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ g (i, j, l)) n) m) ℓ) *
        ((N : ℂ) ^ 3)⁻¹) =
      (((N : ℂ) ^ 3)⁻¹ * ((N : ℂ) ^ 3)⁻¹) *
        ∑ ℓ : ZMod N,
          ZMod.dft (fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ f (i, j, l)) n) m) ℓ *
            star (ZMod.dft (fun i ↦ ZMod.dft (fun j ↦ ZMod.dft (fun l ↦ g (i, j, l)) n) m) ℓ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hmul, sum_zmod_dft_mul_star_eq]
  ring

private lemma sum_inner_dft3D_step2 (f g : GridFunC N) (n : ZMod N) :
    ∑ m : ZMod N, ∑ ℓ : ZMod N, dft3D N f (ℓ, m, n) * star (dft3D N g (ℓ, m, n)) =
      (((N : ℂ) ^ 3)⁻¹ * ((N : ℂ) ^ 3)⁻¹) * (N : ℂ) ^ 2 *
        ∑ i : ZMod N, ∑ j : ZMod N,
          ZMod.dft (fun l ↦ f (i, j, l)) n * star (ZMod.dft (fun l ↦ g (i, j, l)) n) := by
  rw [Finset.sum_congr rfl fun m _ ↦ sum_inner_dft3D_step1 f g m n, ← Finset.mul_sum,
    Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ sum_zmod_dft_mul_star_eq _ _, ← Finset.mul_sum]
  ring

/-- Complex 3D Parseval–Plancherel sesquilinear identity. -/
theorem sum_inner_dft3D_eq (f g : GridFunC N) :
    ∑ k : GridIdx N, dft3D N f k * star (dft3D N g k) =
      ((N : ℂ) ^ 3)⁻¹ * ∑ p : GridIdx N, f p * star (g p) := by
  have hN3 : (N : ℂ) ^ 3 ≠ 0 := natCast_cube_ne_zero N
  calc ∑ k : GridIdx N, dft3D N f k * star (dft3D N g k)
      = ∑ ℓ : ZMod N, ∑ m : ZMod N, ∑ n : ZMod N,
          dft3D N f (ℓ, m, n) * star (dft3D N g (ℓ, m, n)) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ n : ZMod N, ∑ m : ZMod N, ∑ ℓ : ZMod N,
          dft3D N f (ℓ, m, n) * star (dft3D N g (ℓ, m, n)) :=
          sum3_swap fun ℓ m n ↦ dft3D N f (ℓ, m, n) * star (dft3D N g (ℓ, m, n))
    _ = (((N : ℂ) ^ 3)⁻¹ * ((N : ℂ) ^ 3)⁻¹) * (N : ℂ) ^ 3 *
          ∑ i : ZMod N, ∑ j : ZMod N, ∑ l : ZMod N, f (i, j, l) * star (g (i, j, l)) := by
          rw [Finset.sum_congr rfl fun n _ ↦ sum_inner_dft3D_step2 f g n, ← Finset.mul_sum]
          rw [sum3_swap fun n i j ↦
            ZMod.dft (fun l ↦ f (i, j, l)) n * star (ZMod.dft (fun l ↦ g (i, j, l)) n)]
          rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            sum_zmod_dft_mul_star_eq (fun l ↦ f (i, j, l)) (fun l ↦ g (i, j, l))]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun j i ↦ ∑ l : ZMod N, f (i, j, l) * star (g (i, j, l)))]
          ring
    _ = ((N : ℂ) ^ 3)⁻¹ * ∑ p : GridIdx N, f p * star (g p) := by
          rw [show ∑ p : GridIdx N, f p * star (g p) =
            ∑ i : ZMod N, ∑ j : ZMod N, ∑ l : ZMod N, f (i, j, l) * star (g (i, j, l)) by
              simp only [Fintype.sum_prod_type]]
          field_simp [hN3]

/-- Real discrete $L^2$ inner product via 3D Parseval identity:
$\langle f, g \rangle = L^3 \sum_{\ell,m,n} \mathrm{Re}(\hat{f}_{\ell,m,n}
\overline{\hat{g}_{\ell,m,n}})$. -/
theorem innerH_eq_sum_dft3D (L : ℝ) (f g : GridFun N) :
    innerH (meshSize L N) f g =
      L ^ 3 * ∑ k : GridIdx N,
        (dft3D N (fun p ↦ (f p : ℂ)) k * star (dft3D N (fun p ↦ (g p : ℂ)) k)).re := by
  have h := congrArg Complex.re (sum_inner_dft3D_eq (fun p ↦ (f p : ℂ)) (fun p ↦ (g p : ℂ)))
  have hcast : (((N : ℂ) ^ 3)⁻¹).re = ((N : ℝ) ^ 3)⁻¹ := by
    have : ((N : ℂ) ^ 3)⁻¹ = (((N : ℝ) ^ 3)⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have him : (((N : ℂ) ^ 3)⁻¹).im = 0 := by
    have : ((N : ℂ) ^ 3)⁻¹ = (((N : ℝ) ^ 3)⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  simp only [Complex.re_sum, Complex.mul_re, hcast, him, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.ofReal_im] at h
  have hsum : ∑ k : GridIdx N,
      (dft3D N (fun p ↦ (f p : ℂ)) k * star (dft3D N (fun p ↦ (g p : ℂ)) k)).re =
      ((N : ℝ) ^ 3)⁻¹ * ∑ p : GridIdx N, f p * g p := by
    simpa [Complex.mul_re] using h
  rw [hsum, innerH_def, ← natCast_cube_mul_meshSize_cube L N]
  have hN : (N : ℝ) ^ 3 ≠ 0 := natCast_cube_real_ne_zero N
  field_simp [hN]
  exact (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))).symm

/-- Real discrete $\ell^2$ norm via 3D Parseval identity:
$\|f\|_2^2 = L^3 \sum_{\ell,m,n} |\hat{f}_{\ell,m,n}|^2$. -/
theorem norm2H_sq_eq_sum_dft3D {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    norm2H (meshSize L N) f ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  rw [norm2H_sq (meshSize_nonneg N hL.le), innerH_eq_sum_dft3D L f f]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Zero-mode Fourier coefficient equals the discrete spatial average
$\hat{f}_{0,0,0} = \bar{f}$. -/
theorem dft3D_zero_eq_meanH (f : GridFun N) :
    dft3D N (fun p ↦ (f p : ℂ)) (0, 0, 0) = (meanH N f : ℂ) := by
  simp only [dft3D, ZMod.dft_apply, smul_eq_mul, meanH, Fintype.sum_prod_type]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
  push_cast
  ring

/-- Conjugate symmetry of 3D Fourier coefficients for real grid functions:
$\hat{f}_{-\ell,-m,-n} = \overline{\hat{f}_{\ell,m,n}}$. -/
theorem dft3D_ofReal_neg (f : GridFun N) (k : GridIdx N) :
    dft3D N (fun p ↦ (f p : ℂ)) (-k) = star (dft3D N (fun p ↦ (f p : ℂ)) k) := by
  simp only [dft3D, Prod.fst_neg, Prod.snd_neg, ZMod.dft_apply, smul_eq_mul, star_mul,
    star_inv₀, star_pow, star_natCast, star_sum, star_stdAddChar, mul_neg, neg_neg]
  simp_rw [Complex.star_def, Complex.conj_ofReal, mul_comm]

end DiscreteFourier3D

/-! ### 2. Laplacian Eigenvalues and Fourier Diagonalization -/

section Eigenvalues

variable {N : ℕ} [NeZero N]

/-- Discrete Laplacian eigenvalue $\lambda_{\ell,m,n} = \frac{4}{h^2}(\sin^2\frac{\ell\pi h}{L} +
\sin^2\frac{m\pi h}{L} + \sin^2\frac{n\pi h}{L})$. -/
noncomputable def lapEig3D (L : ℝ) (N : ℕ) (k : GridIdx N) : ℝ :=
  let h := meshSize L N
  (4 / h ^ 2) *
    (Real.sin ((k.1.val : ℝ) * Real.pi * h / L) ^ 2 +
      Real.sin ((k.2.1.val : ℝ) * Real.pi * h / L) ^ 2 +
      Real.sin ((k.2.2.val : ℝ) * Real.pi * h / L) ^ 2)

/-- Stabilized sixth-order operator eigenvalue
$\Lambda_{\ell,m,n} = ((1 - \lambda_{\ell,m,n})^2 + \kappa)\lambda_{\ell,m,n}$. -/
noncomputable def stabEig3D (L κ : ℝ) (N : ℕ) (k : GridIdx N) : ℝ :=
  ((1 - lapEig3D L N k) ^ 2 + κ) * lapEig3D L N k

lemma lapEig3D_def (L : ℝ) (N : ℕ) (k : GridIdx N) :
    lapEig3D L N k =
      let h := meshSize L N
      (4 / h ^ 2) *
        (Real.sin ((k.1.val : ℝ) * Real.pi * h / L) ^ 2 +
          Real.sin ((k.2.1.val : ℝ) * Real.pi * h / L) ^ 2 +
          Real.sin ((k.2.2.val : ℝ) * Real.pi * h / L) ^ 2) := rfl

lemma stabEig3D_def (L κ : ℝ) (N : ℕ) (k : GridIdx N) :
    stabEig3D L κ N k = ((1 - lapEig3D L N k) ^ 2 + κ) * lapEig3D L N k := rfl

/-- Exact relation between `lapEig3D` and the 1D `Matrix.periodicLaplacianEig` from
`PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian`. -/
theorem lapEig3D_eq_periodicLaplacianEig {L : ℝ} (hL : 0 < L) (k : GridIdx N) :
    lapEig3D L N k =
      (Matrix.periodicLaplacianEig N k.1 + Matrix.periodicLaplacianEig N k.2.1 +
        Matrix.periodicLaplacianEig N k.2.2) / meshSize L N ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hangle : ∀ r : ZMod N,
      (r.val : ℝ) * Real.pi * meshSize L N / L = Real.pi * (r.val : ℝ) / (N : ℝ) := fun r ↦ by
    rw [meshSize_def]
    field_simp [hL.ne', hN]
  simp only [lapEig3D, Matrix.periodicLaplacianEig_def, hangle]
  ring

omit [NeZero N] in
lemma lapEig3D_nonneg (L : ℝ) (k : GridIdx N) : 0 ≤ lapEig3D L N k := by
  dsimp [lapEig3D]
  positivity

omit [NeZero N] in
@[simp] lemma lapEig3D_zero (L : ℝ) : lapEig3D L N 0 = 0 := by
  simp [lapEig3D]

omit [NeZero N] in
@[simp] lemma lapEig3D_zero_mk (L : ℝ) : lapEig3D L N (0, 0, 0) = 0 :=
  lapEig3D_zero L

lemma lapEig3D_pos {L : ℝ} (hL : 0 < L) {k : GridIdx N} (hk : k ≠ 0) :
    0 < lapEig3D L N k := by
  rw [lapEig3D_eq_periodicLaplacianEig hL]
  refine div_pos ?_ (sq_pos_of_pos (meshSize_pos hL))
  have h1 := Matrix.periodicLaplacianEig_nonneg N k.1
  have h2 := Matrix.periodicLaplacianEig_nonneg N k.2.1
  have h3 := Matrix.periodicLaplacianEig_nonneg N k.2.2
  by_cases hk1 : k.1 ≠ 0
  · linarith [Matrix.periodicLaplacianEig_pos hk1]
  by_cases hk2 : k.2.1 ≠ 0
  · linarith [Matrix.periodicLaplacianEig_pos hk2]
  by_cases hk3 : k.2.2 ≠ 0
  · linarith [Matrix.periodicLaplacianEig_pos hk3]
  push Not at hk1 hk2 hk3
  exfalso
  exact hk (Prod.ext hk1 (Prod.ext hk2 hk3))

private lemma periodicLaplacianEig_neg (r : ZMod N) :
    Matrix.periodicLaplacianEig N (-r) = Matrix.periodicLaplacianEig N r := by
  have : Fact (0 < N) := ⟨NeZero.pos N⟩
  rw [Matrix.periodicLaplacianEig_eq_two_sub_two_cos,
    Matrix.periodicLaplacianEig_eq_two_sub_two_cos]
  by_cases hr : r = 0
  · subst hr; simp
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have : NeZero r := ⟨hr⟩
    have hval : (-r).val = N - r.val := ZMod.val_neg_of_ne_zero r
    have hle : r.val ≤ N := (ZMod.val_lt r).le
    rw [hval, Nat.cast_sub hle]
    have harg : 2 * Real.pi * ((N : ℝ) - (r.val : ℝ)) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (r.val : ℝ) / (N : ℝ) := by
      field_simp [hN]
    rw [harg, Real.cos_two_pi_sub]

lemma lapEig3D_neg {L : ℝ} (hL : 0 < L) (k : GridIdx N) :
    lapEig3D L N (-k) = lapEig3D L N k := by
  rw [lapEig3D_eq_periodicLaplacianEig hL, lapEig3D_eq_periodicLaplacianEig hL,
    Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, Prod.snd_neg, periodicLaplacianEig_neg,
    periodicLaplacianEig_neg, periodicLaplacianEig_neg]

omit [NeZero N] in
lemma stabEig3D_nonneg {L κ : ℝ} (hκ : 0 ≤ κ) (k : GridIdx N) :
    0 ≤ stabEig3D L κ N k := by
  dsimp [stabEig3D]
  have h1 : 0 ≤ (1 - lapEig3D L N k) ^ 2 + κ := by positivity
  exact mul_nonneg h1 (lapEig3D_nonneg L k)

omit [NeZero N] in
@[simp] lemma stabEig3D_zero (L κ : ℝ) : stabEig3D L κ N (0, 0, 0) = 0 := by
  simp [stabEig3D]

lemma stabEig3D_pos {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) {k : GridIdx N} (hk : k ≠ 0) :
    0 < stabEig3D L κ N k := by
  dsimp [stabEig3D]
  have h1 : 0 < (1 - lapEig3D L N k) ^ 2 + κ := by positivity
  exact mul_pos h1 (lapEig3D_pos hL hk)

lemma stabEig3D_neg {L κ : ℝ} (hL : 0 < L) (k : GridIdx N) :
    stabEig3D L κ N (-k) = stabEig3D L κ N k := by
  simp only [stabEig3D, lapEig3D_neg hL]

private lemma dft3D_lapDir1 (f : GridFun N) (ℓ m n : ZMod N) :
    ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) n) m) ℓ =
      (Matrix.periodicLaplacianEig N ℓ : ℂ) *
        ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
          (f (i, j, l) : ℂ)) n) m) ℓ := by
  have hswap1 : ∀ i : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) n) m =
      ZMod.dft (fun l : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) m) n := fun i ↦
    zmod_dft_swap (fun j l ↦ ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) m n
  simp_rw [hswap1]
  rw [zmod_dft_swap (fun i l ↦ ZMod.dft (fun j ↦
    ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) m) ℓ n]
  have hinner : ∀ l : ZMod N,
      ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) m) ℓ =
      (Matrix.periodicLaplacianEig N ℓ : ℂ) *
        ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ (f (i, j, l) : ℂ)) m) ℓ := fun l ↦ by
    rw [zmod_dft_swap (fun i j ↦
      ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) ℓ m,
      zmod_dft_swap (fun i j ↦ (f (i, j, l) : ℂ)) ℓ m]
    have h1d : (fun j : ZMod N ↦ ZMod.dft (fun i : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, l)) i : ℂ)) ℓ) =
        (Matrix.periodicLaplacianEig N ℓ : ℂ) •
          fun j : ZMod N ↦ ZMod.dft (fun i : ZMod N ↦ (f (i, j, l) : ℂ)) ℓ :=
      funext fun j ↦ Matrix.dft_periodicLaplacian_mulVec N (fun i' ↦ f (i', j, l)) ℓ
    rw [h1d, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hinner]
  have hsmul : (fun l : ZMod N ↦ (Matrix.periodicLaplacianEig N ℓ : ℂ) *
      ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ (f (i, j, l) : ℂ)) m) ℓ) =
      (Matrix.periodicLaplacianEig N ℓ : ℂ) • fun l : ZMod N ↦
        ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ (f (i, j, l) : ℂ)) m) ℓ := rfl
  rw [hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul,
    ← zmod_dft_swap (fun i l ↦ ZMod.dft (fun j ↦ (f (i, j, l) : ℂ)) m) ℓ n]
  congr 1
  refine congrArg (fun g ↦ ZMod.dft g ℓ) (funext fun i ↦ ?_)
  exact zmod_dft_swap (fun l j ↦ (f (i, j, l) : ℂ)) n m

private lemma dft3D_lapDir2 (f : GridFun N) (ℓ m n : ZMod N) :
    ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun j' ↦ f (i, j', l)) j : ℂ)) n) m) ℓ =
      (Matrix.periodicLaplacianEig N m : ℂ) *
        ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
          (f (i, j, l) : ℂ)) n) m) ℓ := by
  have hinner : ∀ i : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun j' ↦ f (i, j', l)) j : ℂ)) n) m =
      (Matrix.periodicLaplacianEig N m : ℂ) *
        ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m := fun i ↦ by
    rw [zmod_dft_swap (fun j l ↦
      ((Matrix.periodicLaplacian N *ᵥ fun j' ↦ f (i, j', l)) j : ℂ)) m n,
      zmod_dft_swap (fun j l ↦ (f (i, j, l) : ℂ)) m n]
    have h1d : (fun l : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun j' ↦ f (i, j', l)) j : ℂ)) m) =
        (Matrix.periodicLaplacianEig N m : ℂ) •
          fun l : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ (f (i, j, l) : ℂ)) m :=
      funext fun l ↦ Matrix.dft_periodicLaplacian_mulVec N (fun j' ↦ f (i, j', l)) m
    rw [h1d, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hinner]
  have hsmul : (fun i : ZMod N ↦ (Matrix.periodicLaplacianEig N m : ℂ) *
      ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m) =
      (Matrix.periodicLaplacianEig N m : ℂ) • fun i : ZMod N ↦
        ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m := rfl
  rw [hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]

private lemma dft3D_lapDir3 (f : GridFun N) (ℓ m n : ZMod N) :
    ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun l' ↦ f (i, j, l')) l : ℂ)) n) m) ℓ =
      (Matrix.periodicLaplacianEig N n : ℂ) *
        ZMod.dft (fun i : ZMod N ↦ ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦
          (f (i, j, l) : ℂ)) n) m) ℓ := by
  have h1 : ∀ i j : ZMod N,
      ZMod.dft (fun l : ZMod N ↦
        ((Matrix.periodicLaplacian N *ᵥ fun l' ↦ f (i, j, l')) l : ℂ)) n =
      (Matrix.periodicLaplacianEig N n : ℂ) *
        ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n := fun i j ↦
    Matrix.dft_periodicLaplacian_mulVec N (fun l' ↦ f (i, j, l')) n
  simp_rw [h1]
  have h2 : ∀ i : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ (Matrix.periodicLaplacianEig N n : ℂ) *
        ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m =
      (Matrix.periodicLaplacianEig N n : ℂ) *
        ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m := fun i ↦ by
    have hsmul : (fun j : ZMod N ↦ (Matrix.periodicLaplacianEig N n : ℂ) *
        ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) =
        (Matrix.periodicLaplacianEig N n : ℂ) •
          fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n := rfl
    rw [hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h2]
  have hsmul : (fun i : ZMod N ↦ (Matrix.periodicLaplacianEig N n : ℂ) *
      ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m) =
      (Matrix.periodicLaplacianEig N n : ℂ) • fun i : ZMod N ↦
        ZMod.dft (fun j : ZMod N ↦ ZMod.dft (fun l : ZMod N ↦ (f (i, j, l) : ℂ)) n) m := rfl
  rw [hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]

/-- Fourier diagonalization of $\Delta_h$:
$\widehat{(\Delta_h f)}_{\ell,m,n} = -\lambda_{\ell,m,n} \hat{f}_{\ell,m,n}$. -/
theorem dft3D_lapH {L : ℝ} (hL : 0 < L) (f : GridFun N) (k : GridIdx N) :
    dft3D N (fun p ↦ (lapH (meshSize L N) f p : ℂ)) k =
      (-(lapEig3D L N k : ℂ)) * dft3D N (fun p ↦ (f p : ℂ)) k := by
  obtain ⟨ℓ, m, n⟩ := k
  have hh : (meshSize L N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (meshSize_ne_zero hL.ne')
  have hdecomp : (fun p : GridIdx N ↦ (lapH (meshSize L N) f p : ℂ)) =
      (-((meshSize L N : ℂ) ^ 2)⁻¹) •
        ((fun p : GridIdx N ↦
            ((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', p.2.1, p.2.2)) p.1 : ℂ)) +
          (fun p : GridIdx N ↦
            ((Matrix.periodicLaplacian N *ᵥ fun j' ↦ f (p.1, j', p.2.2)) p.2.1 : ℂ)) +
          (fun p : GridIdx N ↦
            ((Matrix.periodicLaplacian N *ᵥ fun l' ↦ f (p.1, p.2.1, l')) p.2.2 : ℂ))) := by
    ext ⟨i, j, l⟩
    rw [lapH_eq_neg_periodicLaplacian]
    push_cast
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hh]
  rw [hdecomp, dft3D_smul, dft3D_add, dft3D_add]
  simp only [dft3D, dft3D_lapDir1, dft3D_lapDir2, dft3D_lapDir3,
    lapEig3D_eq_periodicLaplacianEig hL, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
  field_simp [hh]

/-- Fourier diagonalization of $\Delta_h^2$:
$\widehat{(\Delta_h^2 f)}_{\ell,m,n} = \lambda_{\ell,m,n}^2 \hat{f}_{\ell,m,n}$. -/
theorem dft3D_lapH2 {L : ℝ} (hL : 0 < L) (f : GridFun N) (k : GridIdx N) :
    dft3D N (fun p ↦ (lapH2 (meshSize L N) f p : ℂ)) k =
      ((lapEig3D L N k : ℂ) ^ 2) * dft3D N (fun p ↦ (f p : ℂ)) k := by
  rw [lapH2_def, dft3D_lapH hL, dft3D_lapH hL]
  ring

/-- Parseval identity for discrete gradient norm:
$\|\nabla_h f\|_2^2 = L^3 \sum_{\ell,m,n} \lambda_{\ell,m,n} |\hat{f}_{\ell,m,n}|^2$. -/
theorem gradNorm2H_sq_eq_sum_dft3D {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    gradNorm2H (meshSize L N) f ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, lapEig3D L N k * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  have h1 : gradNorm2H (meshSize L N) f ^ 2 = -innerH (meshSize L N) f (lapH (meshSize L N) f) := by
    rw [innerH_lapH_self (meshSize_nonneg N hL.le), neg_neg]
  rw [h1, innerH_eq_sum_dft3D L, neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_lapH hL]
  have hstar : star ((-(lapEig3D L N k : ℂ)) * dft3D N (fun p ↦ (f p : ℂ)) k) =
      (-(lapEig3D L N k : ℂ)) * star (dft3D N (fun p ↦ (f p : ℂ)) k) := by
    simp
  rw [hstar]
  have hprod : dft3D N (fun p ↦ (f p : ℂ)) k *
      ((-(lapEig3D L N k : ℂ)) * star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
      (-(lapEig3D L N k : ℂ)) * (dft3D N (fun p ↦ (f p : ℂ)) k *
        star (dft3D N (fun p ↦ (f p : ℂ)) k)) := by ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Parseval identity for discrete Laplacian norm:
$\|\Delta_h f\|_2^2 = L^3 \sum_{\ell,m,n} \lambda_{\ell,m,n}^2 |\hat{f}_{\ell,m,n}|^2$. -/
theorem lapH_norm2H_sq_eq_sum_dft3D {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    norm2H (meshSize L N) (lapH (meshSize L N) f) ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, lapEig3D L N k ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  rw [norm2H_sq_eq_sum_dft3D hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_lapH hL, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (lapEig3D_nonneg L k), mul_pow]

/-- Parseval identity for $\|\nabla_h \Delta_h f\|_2^2$. -/
theorem gradNorm2H_lapH_sq_eq_sum_dft3D {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    gradNorm2H (meshSize L N) (lapH (meshSize L N) f) ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, lapEig3D L N k ^ 3 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  rw [gradNorm2H_sq_eq_sum_dft3D hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_lapH hL, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (lapEig3D_nonneg L k), mul_pow]
  ring

/-- Parseval identity for $\|\Delta_h^2 f\|_2^2$. -/
theorem lapH2_norm2H_sq_eq_sum_dft3D {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    norm2H (meshSize L N) (lapH2 (meshSize L N) f) ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, lapEig3D L N k ^ 4 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  rw [norm2H_sq_eq_sum_dft3D hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_lapH2 hL, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (lapEig3D_nonneg L k), mul_pow]
  ring

/-- Parseval identity for $\|\nabla_h \Delta_h^2 f\|_2^2$. -/
theorem gradNorm2H_lapH2_sq_eq_sum_dft3D {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    gradNorm2H (meshSize L N) (lapH2 (meshSize L N) f) ^ 2 =
      L ^ 3 * ∑ k : GridIdx N, lapEig3D L N k ^ 5 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
  rw [gradNorm2H_sq_eq_sum_dft3D hL]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft3D_lapH2 hL, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (lapEig3D_nonneg L k), mul_pow]
  ring

end Eigenvalues

end Papers.arxiv_2406_06272
