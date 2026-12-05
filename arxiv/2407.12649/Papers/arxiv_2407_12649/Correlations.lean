module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12649.Gaussian
public import Papers.arxiv_2407_12649.Majorana
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fermionic Correlation Matrices for Basis States (Section 2.2)

This module formalizes the exact correlation-matrix identities of Section 2.2 of Cudby and
Strelchuk, *Learning Gaussian Operations and the Matchgate Hierarchy* (`arXiv:2407.12649`,
`main.tex:247-288`), expressing `Γ⁽⁰⁾ = Γ(M |0^n⟩⟨0^n| M†)`, `Γ⁽ˡ⁾ = Γ(M X_l |0^n⟩⟨0^n| X_l M†)`,
and their difference `(Γ⁽ˡ⁾_{jk} - Γ⁽⁰⁾_{jk}) / 2` in terms of `2 × 2` minors of `Q ∈ O(2n)`.

## Main definitions

* `Papers.arxiv_2407_12649.basisProj`: computational basis state projector `|x⟩⟨x|`.
* `Papers.arxiv_2407_12649.ketZero` and `ketFlip`: `|0^n⟩⟨0^n|` and `X_l |0^n⟩⟨0^n| X_l`.
* `Papers.arxiv_2407_12649.gammaZero` and `gammaFlip`: correlation matrices `Γ⁽⁰⁾` and `Γ⁽ˡ⁾`.

## Main results

* `correlationMatrix_basisProj_eq`: exact formula for `Γ(M |x⟩⟨x| M†)_{jk}`.
* `gammaZero_eq` and `gammaFlip_eq`: explicit formulas for `Γ⁽⁰⁾` and `Γ⁽ˡ⁾` (`main.tex:272-282`).
* `gammaFlip_sub_gammaZero_div_two_eq_det`: exact `2 × 2` minor recovery
  `(Γ⁽ˡ⁾_{jk} - Γ⁽⁰⁾_{jk}) / 2 = Q_{2l,j} Q_{2l+1,k} - Q_{2l+1,j} Q_{2l,k}` (`main.tex:282-288`).
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum

/-- Computational basis state density matrix `|x⟩⟨x|` on `n` qubits. -/
noncomputable def basisProj {n : ℕ} (x : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => if u = x ∧ v = x then 1 else 0

/-- All-zero computational basis state density matrix `|0^n⟩⟨0^n|`. -/
noncomputable def ketZero (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  basisProj (fun _ => false)

/-- Single-excitation density matrix `X_l |0^n⟩⟨0^n| X_l` (`main.tex:276`). -/
noncomputable def ketFlip {n : ℕ} (l : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  qubitX l * ketZero n * qubitX l

/-- Correlation matrix `Γ⁽⁰⁾ = Γ(M |0^n⟩⟨0^n| M†)` (`main.tex:259-274`). -/
noncomputable def gammaZero {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  correlationMatrix (M * ketZero n * Mᴴ)

/-- Correlation matrix `Γ⁽ˡ⁾ = Γ(M X_l |0^n⟩⟨0^n| X_l M†)` (`main.tex:276-282`). -/
noncomputable def gammaFlip {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (l : Fin n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  correlationMatrix (M * ketFlip l * Mᴴ)

private theorem trace_mul_basisProj {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Bool) :
    Matrix.trace (A * basisProj x) = A x x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, basisProj]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro u _ hu; refine Finset.sum_eq_zero fun z _ => by simp [hu]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Exact correlation formula for any computational basis state `|x⟩⟨x|` under `M ∈ ℳ₂`:
`Γ(M |x⟩⟨x| M†)_{jk} = - ∑_m (-1)^{x_m} (Q_{2m,j} Q_{2m+1,k} - Q_{2m+1,j} Q_{2m,k})`. -/
theorem correlationMatrix_basisProj_eq {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (x : Fin n → Bool) (j k : Fin (2 * n)) :
    correlationMatrix (M * basisProj x * Mᴴ) j k =
      -∑ m : Fin n, (((if x m then (-1 : ℝ) else 1) *
        (Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
         Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k) : ℝ) : ℂ) := by
  by_cases hjk : j = k
  · subst hjk
    rw [correlationMatrix_diag]
    have hsum0 : ∑ m : Fin n, (((if x m then (-1 : ℝ) else 1) *
        (Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ j -
         Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ j) : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hz : Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ j -
          Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ j = 0 := by ring
      simp [hz]
    rw [hsum0, neg_zero]
  · have hcyc : Matrix.trace ((majorana j * majorana k) * (M * basisProj x * Mᴴ)) =
        Matrix.trace ((Mᴴ * (majorana j * majorana k) * M) * basisProj x) := by
      have h1 : (majorana j * majorana k) * (M * basisProj x * Mᴴ) =
          (majorana j * majorana k * M * basisProj x) * Mᴴ := by simp only [Matrix.mul_assoc]
      have h2 : Mᴴ * (majorana j * majorana k * M * basisProj x) =
          (Mᴴ * (majorana j * majorana k) * M) * basisProj x := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm, h2]
    have hcorr : correlationMatrix (M * basisProj x * Mᴴ) j k =
        Complex.I * (Mᴴ * (majorana j * majorana k) * M) x x := by
      rw [correlationMatrix_of_ne _ hjk, hcyc, trace_mul_basisProj]
    rw [hcorr, conjTranspose_mul_majorana_pair_mul hM hQ hact hjk, Matrix.sum_apply]
    have hinner : ∀ a : Fin (2 * n),
        (∑ b ∈ Finset.univ.filter (fun b => a < b),
          ((Q a j * Q b k - Q b j * Q a k : ℝ) : ℂ) • (majorana a * majorana b)) x x =
        if ha : a.val % 2 = 0 then
          ((Q a j * Q ⟨a.val + 1, by have := a.isLt; omega⟩ k -
            Q ⟨a.val + 1, by have := a.isLt; omega⟩ j * Q a k : ℝ) : ℂ) *
            (Complex.I * (if x ⟨a.val / 2, by have := a.isLt; omega⟩ then (-1 : ℂ) else 1))
        else 0 := by
      intro a
      rw [Matrix.sum_apply]
      by_cases ha_ev : a.val % 2 = 0
      · rw [dite_eq_left ha_ev]
        let b₀ : Fin (2 * n) := ⟨a.val + 1, by have := a.isLt; omega⟩
        have hlt : a < b₀ := Fin.lt_def.mpr (by dsimp only [b₀]; omega)
        have hb₀_mem : b₀ ∈ Finset.univ.filter (fun b => a < b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [Finset.sum_eq_single b₀]
        · have hq : a.val / 2 = b₀.val / 2 := by dsimp only [b₀]; omega
          rw [Matrix.smul_apply, smul_eq_mul, majorana_mul_diag_of_lt hlt x, ite_eq_left hq]
        · intro b hb hne
          have hltb : a < b := (Finset.mem_filter.mp hb).2
          have hq_ne : a.val / 2 ≠ b.val / 2 := by
            intro hq
            apply hne
            have := Fin.lt_def.mp hltb
            exact Fin.ext (by dsimp only [b₀]; omega)
          rw [Matrix.smul_apply, smul_eq_mul, majorana_mul_diag_of_lt hltb x, ite_eq_right hq_ne,
              mul_zero]
        · intro h; exact absurd hb₀_mem h
      · rw [dite_eq_right ha_ev]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hltb : a < b := (Finset.mem_filter.mp hb).2
        have hq_ne : a.val / 2 ≠ b.val / 2 := by
          have := Fin.lt_def.mp hltb; omega
        rw [Matrix.smul_apply, smul_eq_mul, majorana_mul_diag_of_lt hltb x, ite_eq_right hq_ne,
            mul_zero]
    simp_rw [hinner]
    have heven_sum :
        (∑ a : Fin (2 * n), if ha : a.val % 2 = 0 then
          ((Q a j * Q ⟨a.val + 1, by have := a.isLt; omega⟩ k -
            Q ⟨a.val + 1, by have := a.isLt; omega⟩ j * Q a k : ℝ) : ℂ) *
            (Complex.I * (if x ⟨a.val / 2, by have := a.isLt; omega⟩ then (-1 : ℂ) else 1))
        else 0) =
        ∑ m : Fin n,
          ((Q ⟨2 * m.val, by have := m.isLt; omega⟩ j *
              Q ⟨2 * m.val + 1, by have := m.isLt; omega⟩ k -
            Q ⟨2 * m.val + 1, by have := m.isLt; omega⟩ j *
              Q ⟨2 * m.val, by have := m.isLt; omega⟩ k : ℝ) : ℂ) *
            (Complex.I * (if x m then (-1 : ℂ) else 1)) := by
      have hsplit :
          (∑ a : Fin (2 * n), if ha : a.val % 2 = 0 then
            ((Q a j * Q ⟨a.val + 1, by have := a.isLt; omega⟩ k -
              Q ⟨a.val + 1, by have := a.isLt; omega⟩ j * Q a k : ℝ) : ℂ) *
              (Complex.I * (if x ⟨a.val / 2, by have := a.isLt; omega⟩ then (-1 : ℂ) else 1))
          else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * n) => a.val % 2 = 0),
            if ha : a.val % 2 = 0 then
              ((Q a j * Q ⟨a.val + 1, by have := a.isLt; omega⟩ k -
                Q ⟨a.val + 1, by have := a.isLt; omega⟩ j * Q a k : ℝ) : ℂ) *
                (Complex.I * (if x ⟨a.val / 2, by have := a.isLt; omega⟩ then (-1 : ℂ) else 1))
            else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
        have hne : ¬ a.val % 2 = 0 := by simpa using ha
        exact dite_eq_right hne
      rw [hsplit]
      let f : Fin n → Fin (2 * n) := fun m => ⟨2 * m.val, by have := m.isLt; omega⟩
      refine (Finset.sum_bij (fun m _ => f m) ?_ ?_ ?_ ?_).symm
      · intro m _; simp [f]
      · intro m₁ _ m₂ _ h
        have hv := congr_arg Fin.val h; dsimp only [f] at hv; exact Fin.ext (by omega)
      · intro a ha
        have hev : a.val % 2 = 0 := (Finset.mem_filter.mp ha).2
        refine ⟨⟨a.val / 2, by have := a.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only [f]; omega)⟩
      · intro m _
        have hdiv : (⟨(f m).val / 2, by have := (f m).isLt; omega⟩ : Fin n) = m :=
          Fin.ext (by dsimp only [f]; omega)
        have hfm_ev : (f m).val % 2 = 0 := by dsimp only [f]; omega
        rw [dite_eq_left hfm_ev, hdiv]
    rw [heven_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmulI :
        Complex.I *
          (((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
             Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ) *
            (Complex.I * (if x m then (-1 : ℂ) else 1))) =
        -((if x m then (-1 : ℂ) else 1) *
          ((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
            Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ)) := by
      calc
        Complex.I *
            (((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
               Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ) *
              (Complex.I * (if x m then (-1 : ℂ) else 1)))
            = (Complex.I * Complex.I) * ((if x m then (-1 : ℂ) else 1) *
                ((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
                  Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ)) := by ring
        _ = -((if x m then (-1 : ℂ) else 1) *
                ((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
                  Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I, neg_one_mul]
    rw [hmulI]
    cases x m <;> simp

/-- **Section 2.2 correlation identity** (`main.tex:272-274`):
`Γ⁽⁰⁾_{jk} = - ∑_m (Q_{2m,j} Q_{2m+1,k} - Q_{2m+1,j} Q_{2m,k})`. -/
theorem gammaZero_eq {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (j k : Fin (2 * n)) :
    gammaZero M j k =
      -∑ m : Fin n,
        ((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
          Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ) := by
  have h := correlationMatrix_basisProj_eq hM hQ hact (fun _ => false) j k
  simpa [gammaZero, ketZero] using h

private theorem ketFlip_eq_basisProj {n : ℕ} (l : Fin n) :
    ketFlip l = basisProj (Function.update (fun _ => false) l true) := by
  ext u v
  simp only [ketFlip, ketZero, basisProj, Matrix.mul_apply, qubitX_apply_eq]
  set e : Fin n → Bool := Function.update (fun _ => false) l true
  have hflip0 : Function.update (fun _ : Fin n => false) l (!false) = e := rfl
  have hflip_symm : ∀ w : Fin n → Bool,
      ((fun _ : Fin n => false) = Function.update w l (!w l)) ↔ w = e := by
    intro w
    constructor
    · intro hw
      funext j
      by_cases hjl : j = l
      · subst hjl
        have h1 := congr_fun hw j
        simp only [Function.update_self] at h1
        have hwt : w j = true := by cases hwj : w j <;> simp [hwj] at h1 ⊢
        simp [e, hwt]
      · have h1 := congr_fun hw j
        simp only [Function.update_of_ne hjl] at h1
        simp [e, hjl, h1.symm]
    · intro hw; subst hw; funext j; by_cases hjl : j = l <;> simp [e, hjl]
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp only [and_self, ↓reduceIte, mul_one, hflip0, hflip_symm]
      by_cases hu : u = e <;> by_cases hv : v = e <;> simp [hu, hv]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    exact mul_eq_zero_of_left (Finset.sum_eq_zero fun w _ => by simp [hz]) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Section 2.2 flipped correlation identity** (`main.tex:276-282`). -/
theorem gammaFlip_eq {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (l : Fin n) (j k : Fin (2 * n)) :
    gammaFlip M l j k =
      -∑ m : Fin n, (((if m = l then (-1 : ℝ) else 1) *
        (Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
         Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k) : ℝ) : ℂ) := by
  rw [gammaFlip, ketFlip_eq_basisProj l,
      correlationMatrix_basisProj_eq hM hQ hact (Function.update (fun _ => false) l true) j k]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hml : m = l
  · subst hml; simp
  · simp [hml]

/-- **Section 2.2 2-minor recovery identity** (`main.tex:282-288`):
`(Γ⁽ˡ⁾_{jk} - Γ⁽⁰⁾_{jk}) / 2 = Q_{2l,j} Q_{2l+1,k} - Q_{2l+1,j} Q_{2l,k}`. -/
theorem gammaFlip_sub_gammaZero_div_two_eq_det {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν, (Q μ ν : ℂ) • majorana ν)
    (l : Fin n) (j k : Fin (2 * n)) :
    (gammaFlip M l j k - gammaZero M j k) / 2 =
      ((Q ⟨2 * l.val, by omega⟩ j * Q ⟨2 * l.val + 1, by omega⟩ k -
        Q ⟨2 * l.val + 1, by omega⟩ j * Q ⟨2 * l.val, by omega⟩ k : ℝ) : ℂ) := by
  rw [gammaFlip_eq hM hQ hact l j k, gammaZero_eq hM hQ hact j k, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin n,
      ((Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
        Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k : ℝ) : ℂ) -
      (((if m = l then (-1 : ℝ) else 1) *
        (Q ⟨2 * m.val, by omega⟩ j * Q ⟨2 * m.val + 1, by omega⟩ k -
         Q ⟨2 * m.val + 1, by omega⟩ j * Q ⟨2 * m.val, by omega⟩ k) : ℝ) : ℂ) =
      if m = l then
        2 * ((Q ⟨2 * l.val, by omega⟩ j * Q ⟨2 * l.val + 1, by omega⟩ k -
              Q ⟨2 * l.val + 1, by omega⟩ j * Q ⟨2 * l.val, by omega⟩ k : ℝ) : ℂ)
      else 0 := by
    intro m
    by_cases hml : m = l
    · subst hml; simp; ring
    · simp [hml]
  simp_rw [hterm]
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
  simp

end Papers.arxiv_2407_12649
