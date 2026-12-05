module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_04146.ViableBlocks

/-!
# Quadratic Viability Condition and Canonical Linear-System Solver

Formalizes the quadratic necessary condition for viability, the
`n = 10` block-scaling verification, and the explicit unique linear-system solution
`canonicalPathZ` (`\label{cor:guaranteedbest}` setup and Remark L796--798) from
Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`, Section 3).
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_04146

section SystemHelpers

private lemma sum_univ_eq_ite_add_ite {m : ℕ} (f : Fin m → ℝ)
    (p q : Prop) [Decidable p] [Decidable q] (a : p → Fin m) (b : q → Fin m)
    (hne : ∀ hp hq, a hp ≠ b hq) (h0 : ∀ k : Fin m, (∀ hp, k ≠ a hp) → (∀ hq, k ≠ b hq) → f k = 0) :
    ∑ k : Fin m, f k = (if hp : p then f (a hp) else 0) + (if hq : q then f (b hq) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceDIte, zero_add, add_zero]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a hp)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(hne hp hq).symm, Finset.mem_univ (b hq)⟩),
      Finset.sum_eq_zero, add_zero]
    exact fun k hk ↦ h0 k (fun _ ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
      (fun _ ↦ (Finset.mem_erase.mp hk).1)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a hp)), Finset.sum_eq_zero, add_zero]
    exact fun k hk ↦ h0 k (fun _ ↦ (Finset.mem_erase.mp hk).1) (fun h ↦ absurd h hq)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (b hq)), Finset.sum_eq_zero, add_zero]
    exact fun k hk ↦ h0 k (fun h ↦ absurd h hp) (fun _ ↦ (Finset.mem_erase.mp hk).1)
  · exact Finset.sum_eq_zero fun k _ ↦ h0 k (fun h ↦ absurd h hp) (fun h ↦ absurd h hq)

private lemma fin_ext_mul3 {m₁ m₂ : ℕ} (f g : Fin m₁ → ℝ) (h : Fin m₂ → ℝ)
    {i₁ i₂ : Fin m₁} {j₁ j₂ : Fin m₂} (hi : i₁.1 = i₂.1) (hj : j₁.1 = j₂.1) :
    f i₁ * g i₁ * h j₁ = f i₂ * g i₂ * h j₂ := by
  cases Fin.ext hi; cases Fin.ext hj; rfl

end SystemHelpers

/-! ### 5. Quadratic Necessary Condition (`prop_allviablez`) and `n = 10` Example -/

section AllViableZ

private lemma pathMu_block_even {n t b : ℕ} (d : Fin (n - 1) → ℝ) (hab : 2 * t ≤ b)
    (hbn : b < n - 1) :
    (fun r' : Fin ((b - 2 * t + 2 + 1) / 2) ↦ pathMu n d ⟨t + r'.1, by omega⟩) =
      pathMuAux d t • pathMu (b - 2 * t + 2) (blockWeights d (2 * t) b hab hbn) := by
  ext r'; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [pathMu_def, pathMu_def, blockWeights_def]
  exact pathMuAux_shift_even d t (b - 2 * t + 1) (by omega) r'.1 (by have := r'.2; omega)

private lemma pathNu_block_even {n t b : ℕ} (d : Fin (n - 1) → ℝ) (hab : 2 * t ≤ b)
    (hbn : b < n - 1) :
    (fun c' : Fin ((b - 2 * t + 2) / 2) ↦ pathNu n d ⟨t + c'.1, by omega⟩) =
      pathNuAux d t • pathNu (b - 2 * t + 2) (blockWeights d (2 * t) b hab hbn) := by
  ext c'; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [pathNu_def, pathNu_def, blockWeights_def]
  exact pathNuAux_shift_even d t (b - 2 * t + 1) (by omega) c'.1 (by have := c'.2; omega)

private lemma pathMu_block_odd {n t b : ℕ} (d : Fin (n - 1) → ℝ) (hab : 2 * t + 1 ≤ b)
    (hbn : b < n - 1) :
    (fun r' : Fin ((b - (2 * t + 1) + 2) / 2) ↦ pathMu n d ⟨t + 1 + r'.1, by omega⟩) =
      pathMuAux d (t + 1) •
        pathNu (b - (2 * t + 1) + 2) (blockWeights d (2 * t + 1) b hab hbn) := by
  ext r'; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [pathMu_def, pathNu_def, blockWeights_def]
  exact pathMuAux_shift_odd d t (b - (2 * t + 1) + 1) (by omega) r'.1 (by have := r'.2; omega)

private lemma pathNu_block_odd {n t b : ℕ} (d : Fin (n - 1) → ℝ) (hab : 2 * t + 1 ≤ b)
    (hbn : b < n - 1) :
    (fun c' : Fin ((b - (2 * t + 1) + 2 + 1) / 2) ↦ pathNu n d ⟨t + c'.1, by omega⟩) =
      pathNuAux d t • pathMu (b - (2 * t + 1) + 2) (blockWeights d (2 * t + 1) b hab hbn) := by
  ext c'; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [pathNu_def, pathMu_def, blockWeights_def]
  exact pathNuAux_shift_odd d t (b - (2 * t + 1) + 1) (by omega) c'.1 (by have := c'.2; omega)

private lemma pathTMatrix_mulVec_apply {n : ℕ} (d z : Fin (n - 1) → ℝ) (v : Fin (n / 2) → ℝ)
    (r : Fin ((n + 1) / 2)) : (pathTMatrix n d z *ᵥ v) r = (if h : 0 < r.1 then
    d ⟨2 * r.1 - 1, by omega⟩ * z ⟨2 * r.1 - 1, by omega⟩ * v ⟨r.1 - 1, by omega⟩ else 0) +
    (if h : 2 * r.1 < n - 1 then d ⟨2 * r.1, h⟩ * z ⟨2 * r.1, h⟩ * v ⟨r.1, by omega⟩ else 0) := by
  have hr2 := r.2; simp only [mulVec, dotProduct]
  rw [sum_univ_eq_ite_add_ite (fun c ↦ pathTMatrix n d z r c * v c) (0 < r.1) (2 * r.1 < n - 1)
    (fun h ↦ ⟨r.1 - 1, by omega⟩) (fun h ↦ ⟨r.1, by omega⟩)
    (fun _ _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun c h1 h2 ↦ by
      rw [pathTMatrix_apply_eq_zero d z (fun h ↦ h2 (by have := c.2; omega) (Fin.ext h.symm))
        (fun h ↦ h1 (by omega) (Fin.ext (by dsimp; omega))), zero_mul])]
  congr 1
  · refine dite_congr rfl (fun hL ↦ ?_) (fun _ ↦ rfl)
    have hs := pathTMatrix_apply_subdiag d z ⟨r.1 - 1, by omega⟩ (by dsimp; omega)
    have hr : (⟨r.1 - 1 + 1, by omega⟩ : Fin ((n + 1) / 2)) = r := Fin.ext (by dsimp; omega)
    have he : (⟨2 * (r.1 - 1) + 1, by omega⟩ : Fin (n - 1)) = ⟨2 * r.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [show pathTMatrix n d z r ⟨r.1 - 1, by omega⟩ =
      d ⟨2 * r.1 - 1, by omega⟩ * z ⟨2 * r.1 - 1, by omega⟩ by simpa only [hr, he] using hs]
  · refine dite_congr rfl (fun hR ↦ ?_) (fun _ ↦ rfl)
    rw [show pathTMatrix n d z r ⟨r.1, by omega⟩ = d ⟨2 * r.1, hR⟩ * z ⟨2 * r.1, hR⟩ from
      pathTMatrix_apply_diag d z ⟨r.1, by omega⟩]

private lemma pathTMatrix_transpose_mulVec_apply {n : ℕ} (d z : Fin (n - 1) → ℝ)
    (u : Fin ((n + 1) / 2) → ℝ) (c : Fin (n / 2)) : ((pathTMatrix n d z)ᵀ *ᵥ u) c =
    d ⟨2 * c.1, by omega⟩ * z ⟨2 * c.1, by omega⟩ * u ⟨c.1, by omega⟩ +
    (if h : 2 * c.1 + 1 < n - 1 then
    d ⟨2 * c.1 + 1, h⟩ * z ⟨2 * c.1 + 1, h⟩ * u ⟨c.1 + 1, by omega⟩ else 0) := by
  simp only [mulVec, dotProduct, transpose_apply]
  rw [sum_univ_eq_ite_add_ite (fun r ↦ pathTMatrix n d z r c * u r) True (2 * c.1 + 1 < n - 1)
    (fun _ ↦ ⟨c.1, by omega⟩) (fun h ↦ ⟨c.1 + 1, by omega⟩)
    (fun _ _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun r h1 h2 ↦ by
      rw [pathTMatrix_apply_eq_zero d z (fun h ↦ h1 trivial (Fin.ext h))
        (fun h ↦ h2 (by have := r.2; omega) (Fin.ext h)), zero_mul])]
  simp only [↓reduceDIte, pathTMatrix_apply_diag d z c]
  congr 1; refine dite_congr rfl (fun hR ↦ ?_) (fun _ ↦ rfl)
  rw [pathTMatrix_apply_subdiag d z c hR]

private lemma pathTMatrix_mulVec_block_even {n t b : ℕ} {d z : Fin (n - 1) → ℝ}
    (hab : 2 * t ≤ b) (hbn : b < n - 1) (hr : IsNonzeroRun z (2 * t) b)
    (v : Fin (n / 2) → ℝ) (r' : Fin ((b - 2 * t + 2 + 1) / 2)) :
    (pathTMatrix n d z *ᵥ v) ⟨t + r'.1, by omega⟩ = (blockTMatrix d z (2 * t) b hab hbn *ᵥ
    fun c' : Fin ((b - 2 * t + 2) / 2) ↦ v ⟨t + c'.1, by omega⟩) r' := by
  have hr' := (isNonzeroRun_iff z (2 * t) b).mp hr
  rw [blockTMatrix_def, pathTMatrix_mulVec_apply, pathTMatrix_mulVec_apply]; congr 1
  · by_cases h0 : 0 < r'.1
    · simp only [h0, show 0 < t + r'.1 by omega, ↓reduceDIte, blockWeights_apply, blockSubvec_apply]
      exact fin_ext_mul3 d z v (by dsimp; omega) (by dsimp; omega)
    · simp only [h0, ↓reduceDIte]; split_ifs with ht
      · simp [show z ⟨2 * (t + r'.1) - 1, by omega⟩ = 0 by
          convert hr'.2.2.2.1 (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl
  · by_cases hR : 2 * r'.1 < b - 2 * t + 2 - 1
    · simp only [hR, show 2 * (t + r'.1) < n - 1 by omega, ↓reduceDIte, blockWeights_apply,
        blockSubvec_apply]; exact fin_ext_mul3 d z v (by dsimp; omega) rfl
    · simp only [hR, ↓reduceDIte]; split_ifs with h1
      · simp [show z ⟨2 * (t + r'.1), h1⟩ = 0 by
          convert hr'.2.2.2.2 (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl

private lemma pathTMatrix_transpose_mulVec_block_even {n t b : ℕ} {d z : Fin (n - 1) → ℝ}
    (hab : 2 * t ≤ b) (hbn : b < n - 1) (hr : IsNonzeroRun z (2 * t) b)
    (u : Fin ((n + 1) / 2) → ℝ) (c' : Fin ((b - 2 * t + 2) / 2)) :
    ((pathTMatrix n d z)ᵀ *ᵥ u) ⟨t + c'.1, by omega⟩ = ((blockTMatrix d z (2 * t) b hab hbn)ᵀ *ᵥ
    fun r' : Fin ((b - 2 * t + 2 + 1) / 2) ↦ u ⟨t + r'.1, by omega⟩) c' := by
  have hr' := (isNonzeroRun_iff z (2 * t) b).mp hr
  rw [blockTMatrix_def, pathTMatrix_transpose_mulVec_apply, pathTMatrix_transpose_mulVec_apply]
  congr 1
  · simp only [blockWeights_apply, blockSubvec_apply]
    exact fin_ext_mul3 d z u (by dsimp; omega) rfl
  · by_cases hR : 2 * c'.1 + 1 < b - 2 * t + 2 - 1
    · simp only [hR, show 2 * (t + c'.1) + 1 < n - 1 by omega, ↓reduceDIte, blockWeights_apply,
        blockSubvec_apply]; exact fin_ext_mul3 d z u (by dsimp; omega) (by dsimp; omega)
    · simp only [hR, ↓reduceDIte]; split_ifs with h1
      · simp [show z ⟨2 * (t + c'.1) + 1, h1⟩ = 0 by
          convert hr'.2.2.2.2 (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl

private lemma pathTMatrix_mulVec_block_odd {n t b : ℕ} {d z : Fin (n - 1) → ℝ}
    (hab : 2 * t + 1 ≤ b) (hbn : b < n - 1) (hr : IsNonzeroRun z (2 * t + 1) b)
    (v : Fin (n / 2) → ℝ) (r' : Fin ((b - (2 * t + 1) + 2) / 2)) :
    (pathTMatrix n d z *ᵥ v) ⟨t + 1 + r'.1, by omega⟩ =
    ((blockTMatrix d z (2 * t + 1) b hab hbn)ᵀ *ᵥ
    fun c' : Fin ((b - (2 * t + 1) + 2 + 1) / 2) ↦ v ⟨t + c'.1, by omega⟩) r' := by
  have hr' := (isNonzeroRun_iff z (2 * t + 1) b).mp hr
  rw [blockTMatrix_def, pathTMatrix_mulVec_apply, pathTMatrix_transpose_mulVec_apply]
  simp only [show 0 < t + 1 + r'.1 by omega, ↓reduceDIte]; congr 1
  · simp only [blockWeights_apply, blockSubvec_apply]
    exact fin_ext_mul3 d z v (by dsimp; omega) (by dsimp; omega)
  · by_cases hR : 2 * r'.1 + 1 < b - (2 * t + 1) + 2 - 1
    · simp only [hR, show 2 * (t + 1 + r'.1) < n - 1 by omega, ↓reduceDIte, blockWeights_apply,
        blockSubvec_apply]; exact fin_ext_mul3 d z v (by dsimp; omega) (by dsimp; omega)
    · simp only [hR, ↓reduceDIte]; split_ifs with h1
      · simp [show z ⟨2 * (t + 1 + r'.1), h1⟩ = 0 by
          convert hr'.2.2.2.2 (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl

private lemma pathTMatrix_transpose_mulVec_block_odd {n t b : ℕ} {d z : Fin (n - 1) → ℝ}
    (hab : 2 * t + 1 ≤ b) (hbn : b < n - 1) (hr : IsNonzeroRun z (2 * t + 1) b)
    (u : Fin ((n + 1) / 2) → ℝ) (c' : Fin ((b - (2 * t + 1) + 2 + 1) / 2)) :
    ((pathTMatrix n d z)ᵀ *ᵥ u) ⟨t + c'.1, by omega⟩ = (blockTMatrix d z (2 * t + 1) b hab hbn *ᵥ
    fun r' : Fin ((b - (2 * t + 1) + 2) / 2) ↦ u ⟨t + 1 + r'.1, by omega⟩) c' := by
  have hr' := (isNonzeroRun_iff z (2 * t + 1) b).mp hr
  rw [blockTMatrix_def, pathTMatrix_transpose_mulVec_apply, pathTMatrix_mulVec_apply]; congr 1
  · by_cases h0 : 0 < c'.1
    · simp only [h0, ↓reduceDIte, blockWeights_apply, blockSubvec_apply]
      exact fin_ext_mul3 d z u (by dsimp; omega) (by dsimp; omega)
    · simp only [h0, ↓reduceDIte]; simp [show z ⟨2 * (t + c'.1), by omega⟩ = 0 by
        convert hr'.2.2.2.1 (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)]
  · by_cases hR : 2 * c'.1 < b - (2 * t + 1) + 2 - 1
    · simp only [hR, show 2 * (t + c'.1) + 1 < n - 1 by omega, ↓reduceDIte, blockWeights_apply,
        blockSubvec_apply]; exact fin_ext_mul3 d z u (by dsimp; omega) (by dsimp; omega)
    · simp only [hR, ↓reduceDIte]; split_ifs with h1
      · simp [show z ⟨2 * (t + c'.1) + 1, h1⟩ = 0 by
          convert hr'.2.2.2.2 (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl

private lemma block_eigen_mu_nu {m : ℕ} (hm : 2 ≤ m) {f u : Fin (m - 1) → ℝ}
    (h1 : pathTMatrix m f u *ᵥ pathUnitY m f = pathUnitX m f)
    (h2 : (pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f = pathUnitY m f) :
    pathTMatrix m f u *ᵥ ((pathTMatrix m f u)ᵀ *ᵥ pathMu m f) = pathMu m f ∧
    (pathTMatrix m f u)ᵀ *ᵥ (pathTMatrix m f u *ᵥ pathNu m f) = pathNu m f := by
  have hμ : pathMu m f = ‖WithLp.toLp 2 (pathMu m f)‖ • pathUnitX m f := by
    rw [pathUnitX_def, smul_smul, mul_inv_cancel₀ (pathMu_norm_pos (by omega) f).ne', one_smul]
  have hν : pathNu m f = ‖WithLp.toLp 2 (pathNu m f)‖ • pathUnitY m f := by
    rw [pathUnitY_def, smul_smul, mul_inv_cancel₀ (pathNu_norm_pos hm f).ne', one_smul]
  exact ⟨by conv_lhs => rw [hμ]; rw [mulVec_smul, h2, mulVec_smul, h1, ← hμ],
    by conv_lhs => rw [hν]; rw [mulVec_smul, h1, mulVec_smul, h2, ← hν]⟩

private lemma prop_allviablez_of_run {n a b : ℕ} {d z : Fin (n - 1) → ℝ} (hz : IsViable d z)
    (hrab : IsNonzeroRun z a b) : (∀ r : Fin ((n + 1) / 2), (a + 1) / 2 ≤ r.1 → r.1 ≤ (b + 1) / 2 →
    (pathTMatrix n d z *ᵥ ((pathTMatrix n d z)ᵀ *ᵥ pathMu n d)) r = pathMu n d r) ∧
    (∀ c : Fin (n / 2), a / 2 ≤ c.1 → c.1 ≤ b / 2 →
    ((pathTMatrix n d z)ᵀ *ᵥ (pathTMatrix n d z *ᵥ pathNu n d)) c = pathNu n d c) := by
  have hrab' := (isNonzeroRun_iff z a b).mp hrab
  have hab : a ≤ b := hrab'.1; have hbn : b < n - 1 := hrab'.2.1
  have hz_blk := ((isViable_iff d z).mp hz).2.2 a b hab hbn hrab
  rw [blockTMatrix_def] at hz_blk
  obtain ⟨heig_mu, heig_nu⟩ := block_eigen_mu_nu (m := b - a + 2) (by omega) hz_blk.1 hz_blk.2
  rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain rfl : a = 2 * t := by omega
    refine ⟨fun r hr1 hr2 ↦ ?_, fun c hc1 hc2 ↦ ?_⟩
    · let r' : Fin ((b - 2 * t + 2 + 1) / 2) := ⟨r.1 - t, by omega⟩
      have h1 : (fun c' : Fin ((b - 2 * t + 2) / 2) ↦
          ((pathTMatrix n d z)ᵀ *ᵥ pathMu n d) ⟨t + c'.1, by omega⟩) =
          (blockTMatrix d z (2 * t) b hab hbn)ᵀ *ᵥ
            (pathMuAux d t • pathMu (b - 2 * t + 2) (blockWeights d (2 * t) b hab hbn)) := by
        ext c'; rw [pathTMatrix_transpose_mulVec_block_even hab hbn hrab, pathMu_block_even]
      rw [show r = ⟨t + r'.1, by omega⟩ from Fin.ext (by dsimp [r']; omega),
        pathTMatrix_mulVec_block_even hab hbn hrab, h1, mulVec_smul, mulVec_smul, blockTMatrix_def,
        heig_mu]; exact (congrFun (pathMu_block_even d hab hbn) r').symm
    · let c' : Fin ((b - 2 * t + 2) / 2) := ⟨c.1 - t, by omega⟩
      have h1 : (fun r' : Fin ((b - 2 * t + 2 + 1) / 2) ↦
          (pathTMatrix n d z *ᵥ pathNu n d) ⟨t + r'.1, by omega⟩) =
          blockTMatrix d z (2 * t) b hab hbn *ᵥ
            (pathNuAux d t • pathNu (b - 2 * t + 2) (blockWeights d (2 * t) b hab hbn)) := by
        ext r'; rw [pathTMatrix_mulVec_block_even hab hbn hrab, pathNu_block_even]
      rw [show c = ⟨t + c'.1, by omega⟩ from Fin.ext (by dsimp [c']; omega),
        pathTMatrix_transpose_mulVec_block_even hab hbn hrab, h1, mulVec_smul, mulVec_smul,
        blockTMatrix_def, heig_nu]; exact (congrFun (pathNu_block_even d hab hbn) c').symm
  · subst ht; refine ⟨fun r hr1 hr2 ↦ ?_, fun c hc1 hc2 ↦ ?_⟩
    · let r' : Fin ((b - (2 * t + 1) + 2) / 2) := ⟨r.1 - (t + 1), by omega⟩
      have h1 : (fun c' : Fin ((b - (2 * t + 1) + 2 + 1) / 2) ↦
          ((pathTMatrix n d z)ᵀ *ᵥ pathMu n d) ⟨t + c'.1, by omega⟩) =
          blockTMatrix d z (2 * t + 1) b hab hbn *ᵥ (pathMuAux d (t + 1) •
            pathNu (b - (2 * t + 1) + 2) (blockWeights d (2 * t + 1) b hab hbn)) := by
        ext c'; rw [pathTMatrix_transpose_mulVec_block_odd hab hbn hrab, pathMu_block_odd]
      rw [show r = ⟨t + 1 + r'.1, by omega⟩ from Fin.ext (by dsimp [r']; omega),
        pathTMatrix_mulVec_block_odd hab hbn hrab, h1, mulVec_smul, mulVec_smul, blockTMatrix_def,
        heig_nu]; exact (congrFun (pathMu_block_odd d hab hbn) r').symm
    · let c' : Fin ((b - (2 * t + 1) + 2 + 1) / 2) := ⟨c.1 - t, by omega⟩
      have h1 : (fun r' : Fin ((b - (2 * t + 1) + 2) / 2) ↦
          (pathTMatrix n d z *ᵥ pathNu n d) ⟨t + 1 + r'.1, by omega⟩) =
          (blockTMatrix d z (2 * t + 1) b hab hbn)ᵀ *ᵥ (pathNuAux d t •
            pathMu (b - (2 * t + 1) + 2) (blockWeights d (2 * t + 1) b hab hbn)) := by
        ext r'; rw [pathTMatrix_mulVec_block_odd hab hbn hrab, pathNu_block_odd]
      rw [show c = ⟨t + c'.1, by omega⟩ from Fin.ext (by dsimp [c']; omega),
        pathTMatrix_transpose_mulVec_block_odd hab hbn hrab, h1, mulVec_smul, mulVec_smul,
        blockTMatrix_def, heig_mu]; exact (congrFun (pathNu_block_odd d hab hbn) c').symm

/-- **Quadratic necessary condition for viability**: for `2 ≤ n`
and any viable `z`, `(T(z) * T(z)ᵀ) *ᵥ μ = μ` and `(T(z)ᵀ * T(z)) *ᵥ ν = ν`. -/
theorem prop_allviablez {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ} (hz : IsViable d z) :
    (pathTMatrix n d z * (pathTMatrix n d z)ᵀ) *ᵥ pathMu n d = pathMu n d ∧
    ((pathTMatrix n d z)ᵀ * pathTMatrix n d z) *ᵥ pathNu n d = pathNu n d := by
  have hno := (hasNoIsolatedZero_iff z).mp ((isViable_iff d z).mp hz).2.1
  refine ⟨?_, ?_⟩
  · ext r; rw [← mulVec_mulVec]
    have hi : ∃ i : Fin (n - 1), z i ≠ 0 ∧ (i.1 + 1) / 2 = r.1 := by
      by_cases hr0 : r.1 = 0
      · exact ⟨⟨0, by omega⟩, hno.1 (by omega), by dsimp; omega⟩
      · by_cases hrend : 2 * r.1 < n - 1
        · rcases hno.2.2 (2 * r.1 - 1) (by omega) with h | h
          · exact ⟨⟨2 * r.1 - 1, by omega⟩, h, by dsimp; omega⟩
          · exact ⟨⟨2 * r.1, hrend⟩, by convert h using 2; exact Fin.ext (by dsimp; omega),
              by dsimp; omega⟩
        · exact ⟨⟨n - 2, by omega⟩, hno.2.1 (by omega), by have := r.2; dsimp; omega⟩
    obtain ⟨i, hzi, hir⟩ := hi; obtain ⟨a, b, hrab, ha, hb⟩ := exists_isNonzeroRun_of_ne_zero hzi
    exact (prop_allviablez_of_run hz hrab).1 r (by omega) (by omega)
  · ext c; rw [← mulVec_mulVec]
    have hi : ∃ i : Fin (n - 1), z i ≠ 0 ∧ i.1 / 2 = c.1 := by
      by_cases hcend : 2 * c.1 + 1 < n - 1
      · rcases hno.2.2 (2 * c.1) hcend with h | h
        · exact ⟨⟨2 * c.1, by omega⟩, h, by dsimp; omega⟩
        · exact ⟨⟨2 * c.1 + 1, hcend⟩, h, by dsimp; omega⟩
      · exact ⟨⟨n - 2, by omega⟩, hno.2.1 (by omega), by have := c.2; dsimp; omega⟩
    obtain ⟨i, hzi, hic⟩ := hi; obtain ⟨a, b, hrab, ha, hb⟩ := exists_isNonzeroRun_of_ne_zero hzi
    exact (prop_allviablez_of_run hz hrab).2 c (by omega) (by omega)

/-- Concrete `n = 10` example illustrating the `truncPathMu` / `truncPathNu` scaling across the
three blocks `(0, 1)`, `(3, 4)`, and `(6, 8)` (0-indexed). -/
theorem example_n10 (d : Fin 9 → ℝ) :
    truncPathMu (n := 10) d 0 1 (by omega) (by omega) =
        pathMu 10 d ⟨0, by omega⟩ • pathMu 3 (blockWeights (n := 10) d 0 1 (by omega) (by omega)) ∧
      truncPathMu (n := 10) d 3 4 (by omega) (by omega) =
        pathMu 10 d ⟨2, by omega⟩ • pathNu 3 (blockWeights (n := 10) d 3 4 (by omega) (by omega)) ∧
      truncPathMu (n := 10) d 6 8 (by omega) (by omega) =
        pathMu 10 d ⟨3, by omega⟩ • pathMu 4 (blockWeights (n := 10) d 6 8 (by omega) (by omega)) ∧
      truncPathNu (n := 10) d 0 1 (by omega) (by omega) =
        pathNu 10 d ⟨0, by omega⟩ • pathNu 3 (blockWeights (n := 10) d 0 1 (by omega) (by omega)) ∧
      truncPathNu (n := 10) d 3 4 (by omega) (by omega) =
        pathNu 10 d ⟨1, by omega⟩ • pathMu 3 (blockWeights (n := 10) d 3 4 (by omega) (by omega)) ∧
      truncPathNu (n := 10) d 6 8 (by omega) (by omega) = pathNu 10 d ⟨3, by omega⟩ •
        pathNu 4 (blockWeights (n := 10) d 6 8 (by omega) (by omega)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp only [truncPathMu_apply, Pi.smul_apply, smul_eq_mul, pathMu_def, blockWeights_def]
    exact pathMuAux_shift_even (n := 10) d 0 2 (by omega) i.1 (by omega)
  · ext i; simp only [truncPathMu_apply, Pi.smul_apply, smul_eq_mul, pathMu_def, pathNu_def,
      blockWeights_def]; exact pathMuAux_shift_odd (n := 10) d 1 2 (by omega) i.1 (by omega)
  · ext i; simp only [truncPathMu_apply, Pi.smul_apply, smul_eq_mul, pathMu_def, blockWeights_def]
    exact pathMuAux_shift_even (n := 10) d 3 3 (by omega) i.1 (by omega)
  · ext i; simp only [truncPathNu_apply, Pi.smul_apply, smul_eq_mul, pathNu_def, blockWeights_def]
    exact pathNuAux_shift_even (n := 10) d 0 2 (by omega) i.1 (by omega)
  · ext i; simp only [truncPathNu_apply, Pi.smul_apply, smul_eq_mul, pathMu_def, pathNu_def,
      blockWeights_def]; exact pathNuAux_shift_odd (n := 10) d 1 2 (by omega) i.1 (by omega)
  · ext i; simp only [truncPathNu_apply, Pi.smul_apply, smul_eq_mul, pathNu_def, blockWeights_def]
    exact pathNuAux_shift_even (n := 10) d 3 3 (by omega) i.1 (by omega)

end AllViableZ

/-! ### 6. Unique Linear-System Solution `canonicalPathZ` -/

section CanonicalSolver

/-- Explicit unique solution `z` of the linear system `T(d, z) *ᵥ y(d) = x(d)` and
`T(d, z)ᵀ *ᵥ x(d) = y(d)` (0-indexed). -/
noncomputable def canonicalPathZ {n : ℕ} (d : Fin (n - 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ let M := ‖WithLp.toLp 2 (pathMu n d)‖; let N := ‖WithLp.toLp 2 (pathNu n d)‖
    if h0 : i.1 = 0 then N / (d ⟨0, by have := i.2; omega⟩ * M)
    else if hodd : i.1 % 2 = 1 then
      (‖WithLp.toLp 2 (prefixPathNu n d (i.1 / 2 + 1) (by have := i.2; omega))‖ ^ 2 * M ^ 2 -
        ‖WithLp.toLp 2 (prefixPathMu n d (i.1 / 2 + 1) (by have := i.2; omega))‖ ^ 2 * N ^ 2) /
        (d ⟨0, by have := i.2; omega⟩ * M * N)
    else
      (‖WithLp.toLp 2 (prefixPathMu n d (i.1 / 2 + 1) (by have := i.2; omega))‖ ^ 2 * N ^ 2 -
        ‖WithLp.toLp 2 (prefixPathNu n d (i.1 / 2) (by have := i.2; omega))‖ ^ 2 * M ^ 2) /
        (d ⟨0, by have := i.2; omega⟩ * M * N)

/-- Definitional expansion of `canonicalPathZ`. -/
theorem canonicalPathZ_def {n : ℕ} (d : Fin (n - 1) → ℝ) : canonicalPathZ d = fun i ↦
    let M := ‖WithLp.toLp 2 (pathMu n d)‖; let N := ‖WithLp.toLp 2 (pathNu n d)‖
      if h0 : i.1 = 0 then N / (d ⟨0, by have := i.2; omega⟩ * M)
      else if hodd : i.1 % 2 = 1 then
        (‖WithLp.toLp 2 (prefixPathNu n d (i.1 / 2 + 1) (by have := i.2; omega))‖ ^ 2 * M ^ 2 -
          ‖WithLp.toLp 2 (prefixPathMu n d (i.1 / 2 + 1) (by have := i.2; omega))‖ ^ 2 * N ^ 2) /
          (d ⟨0, by have := i.2; omega⟩ * M * N)
      else
        (‖WithLp.toLp 2 (prefixPathMu n d (i.1 / 2 + 1) (by have := i.2; omega))‖ ^ 2 * N ^ 2 -
          ‖WithLp.toLp 2 (prefixPathNu n d (i.1 / 2) (by have := i.2; omega))‖ ^ 2 * M ^ 2) /
          (d ⟨0, by have := i.2; omega⟩ * M * N) := by rfl

private lemma norm_prefixPathMu_congr {n : ℕ} (k₁ k₂ : ℕ) (h1 : k₁ ≤ (n + 1) / 2)
    (h2 : k₂ ≤ (n + 1) / 2) (heq : k₁ = k₂) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathMu n d k₁ h1)‖ = ‖WithLp.toLp 2 (prefixPathMu n d k₂ h2)‖ := by
  subst heq; rfl

private lemma norm_prefixPathNu_congr {n : ℕ} (k₁ k₂ : ℕ) (h1 : k₁ ≤ n / 2)
    (h2 : k₂ ≤ n / 2) (heq : k₁ = k₂) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathNu n d k₁ h1)‖ = ‖WithLp.toLp 2 (prefixPathNu n d k₂ h2)‖ := by
  subst heq; rfl

/-- Evaluation of `canonicalPathZ` at index `0`. -/
theorem canonicalPathZ_zero {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    canonicalPathZ d ⟨0, by omega⟩ =
    ‖WithLp.toLp 2 (pathNu n d)‖ / (d ⟨0, by omega⟩ * ‖WithLp.toLp 2 (pathMu n d)‖) := by
  rw [canonicalPathZ_def]; simp

/-- Evaluation of `canonicalPathZ` at odd index `2 * k + 1` (1-based `2(k + 1)`). -/
theorem canonicalPathZ_odd {n k : ℕ} (hk : 2 * k + 1 < n - 1) (d : Fin (n - 1) → ℝ) :
    canonicalPathZ d ⟨2 * k + 1, hk⟩ = (‖WithLp.toLp 2 (prefixPathNu n d (k + 1) (by omega))‖ ^ 2 *
    ‖WithLp.toLp 2 (pathMu n d)‖ ^ 2 - ‖WithLp.toLp 2 (prefixPathMu n d (k + 1) (by omega))‖ ^ 2 *
    ‖WithLp.toLp 2 (pathNu n d)‖ ^ 2) /
    (d ⟨0, by omega⟩ * ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖) := by
  rw [canonicalPathZ_def]; dsimp only
  simp only [show 2 * k + 1 ≠ 0 by omega, show (2 * k + 1) % 2 = 1 by omega, ↓reduceDIte]
  rw [norm_prefixPathNu_congr ((2 * k + 1) / 2 + 1) (k + 1) _ (by omega) (by omega) d,
    norm_prefixPathMu_congr ((2 * k + 1) / 2 + 1) (k + 1) _ (by omega) (by omega) d]

/-- Evaluation of `canonicalPathZ` at positive even index `2 * k + 2` (1-based `2(k + 1) + 1`). -/
theorem canonicalPathZ_even_succ {n k : ℕ} (hk : 2 * k + 2 < n - 1) (d : Fin (n - 1) → ℝ) :
    canonicalPathZ d ⟨2 * k + 2, hk⟩ = (‖WithLp.toLp 2 (prefixPathMu n d (k + 2) (by omega))‖ ^ 2 *
    ‖WithLp.toLp 2 (pathNu n d)‖ ^ 2 - ‖WithLp.toLp 2 (prefixPathNu n d (k + 1) (by omega))‖ ^ 2 *
    ‖WithLp.toLp 2 (pathMu n d)‖ ^ 2) /
    (d ⟨0, by omega⟩ * ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖) := by
  rw [canonicalPathZ_def]; dsimp only
  simp only [show 2 * k + 2 ≠ 0 by omega, show (2 * k + 2) % 2 ≠ 1 by omega, ↓reduceDIte]
  rw [norm_prefixPathMu_congr ((2 * k + 2) / 2 + 1) (k + 2) _ (by omega) (by omega) d,
    norm_prefixPathNu_congr ((2 * k + 2) / 2) (k + 1) _ (by omega) (by omega) d]

private lemma sum_sq_prefixPathMu_one {n : ℕ} (hn : 1 ≤ n) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathMu n d 1 (by omega))‖ ^ 2 = 1 := by
  rw [sum_sq_prefixPathMu, Finset.sum_range_one, pathMuAux_zero, one_pow]

private lemma sum_sq_prefixPathNu_one {n : ℕ} (hn : 2 ≤ n) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathNu n d 1 (by omega))‖ ^ 2 = 1 := by
  rw [sum_sq_prefixPathNu, Finset.sum_range_one, pathNuAux_zero, one_pow]

private lemma norm_sq_prefixPathMu_of_eq_len {n k : ℕ} (hk : k ≤ (n + 1) / 2)
    (heq : k = (n + 1) / 2) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathMu n d k hk)‖ ^ 2 = ‖WithLp.toLp 2 (pathMu n d)‖ ^ 2 := by
  subst heq; exact sum_sq_prefixPathMu_full n d

private lemma norm_sq_prefixPathNu_of_eq_len {n k : ℕ} (hk : k ≤ n / 2)
    (heq : k = n / 2) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (prefixPathNu n d k hk)‖ ^ 2 = ‖WithLp.toLp 2 (pathNu n d)‖ ^ 2 := by
  subst heq; exact sum_sq_prefixPathNu_full n d

/-- `canonicalPathZ d` solves the linear system `T(z) *ᵥ y = x` and `T(z)ᵀ *ᵥ x = y`. -/
theorem canonicalPathZ_solves_system {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) : pathTMatrix n d (canonicalPathZ d) *ᵥ pathUnitY n d = pathUnitX n d ∧
    (pathTMatrix n d (canonicalPathZ d))ᵀ *ᵥ pathUnitX n d = pathUnitY n d := by
  set M := ‖WithLp.toLp 2 (pathMu n d)‖; set N := ‖WithLp.toLp 2 (pathNu n d)‖
  have hM : 0 < M := pathMu_norm_pos (by omega) d; have hN : 0 < N := pathNu_norm_pos hn d
  have hd0 : 0 < d ⟨0, by omega⟩ := hd _; have hdne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have h_even_coeff : ∀ c : Fin (n / 2), d ⟨2 * c.1, by have := c.2; omega⟩ * pathUnitY n d c =
        d ⟨0, by omega⟩ / (pathMu n d ⟨c.1, by have := c.2; omega⟩ * N) ∧
      d ⟨2 * c.1, by have := c.2; omega⟩ * pathUnitX n d ⟨c.1, by have := c.2; omega⟩ =
        d ⟨0, by omega⟩ / (pathNu n d c * M) := fun c ↦ by
    have hc := pathMu_mul_pathNu_mul_d_even hdne c
    have hμ := (pathMu_pos hd ⟨c.1, by have := c.2; omega⟩).ne'; have hν := (pathNu_pos hd c).ne'
    rw [pathUnitY_apply, pathUnitX_apply]
    change d _ * (pathNu n d c / N) = _ ∧ d _ * (pathMu n d _ / M) = _
    exact ⟨by field_simp [hμ, hN.ne']; linarith, by field_simp [hν, hM.ne']; linarith⟩
  have h_odd_coeff : ∀ (c : Fin (n / 2)) (hc : 2 * c.1 + 1 < n - 1),
      d ⟨2 * c.1 + 1, hc⟩ * pathUnitY n d c =
        d ⟨0, by omega⟩ / (pathMu n d ⟨c.1 + 1, by omega⟩ * N) ∧
      d ⟨2 * c.1 + 1, hc⟩ * pathUnitX n d ⟨c.1 + 1, by omega⟩ =
        d ⟨0, by omega⟩ / (pathNu n d c * M) := fun c hc ↦ by
    have hodd := pathMu_succ_mul_pathNu_mul_d_odd hdne c hc
    have hμ := (pathMu_pos hd ⟨c.1 + 1, by omega⟩).ne'; have hν := (pathNu_pos hd c).ne'
    rw [pathUnitY_apply, pathUnitX_apply]
    change d _ * (pathNu n d c / N) = _ ∧ d _ * (pathMu n d _ / M) = _
    exact ⟨by field_simp [hμ, hN.ne']; linarith, by field_simp [hν, hM.ne']; linarith⟩
  have h_alg : ∀ {x Y X num : ℝ}, x ≠ 0 → Y ≠ 0 → X ≠ 0 → num = x ^ 2 * Y ^ 2 →
      (d ⟨0, by omega⟩ / (x * Y)) * (num / (d ⟨0, by omega⟩ * X * Y)) = x / X :=
    fun hx hY hX hnum ↦ by field_simp [hd0.ne', hx, hY, hX]; linear_combination hnum
  constructor
  · ext ⟨rval, hrlt⟩; rw [pathTMatrix_mulVec_apply]; cases rval with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceDIte, show 2 * 0 < n - 1 by omega, zero_add]
      rw [pathUnitX_apply, pathUnitY_apply, pathMu_zero (by omega), pathNu_zero hn,
        canonicalPathZ_zero hn d]
      change d ⟨0, _⟩ * (N / (d ⟨0, _⟩ * M)) * (1 / N) = 1 / M; field_simp [hd0.ne', hM.ne', hN.ne']
    | succ k =>
      have hodd_lt : 2 * k + 1 < n - 1 := by omega
      have hμ := (pathMu_pos hd ⟨k + 1, hrlt⟩).ne'; simp only [Nat.succ_pos k, ↓reduceDIte]
      have hL_eq : d ⟨2 * (k + 1) - 1, by omega⟩ * canonicalPathZ d ⟨2 * (k + 1) - 1, by omega⟩ *
            pathUnitY n d ⟨k + 1 - 1, by omega⟩ =
          (d ⟨0, by omega⟩ / (pathMu n d ⟨k + 1, hrlt⟩ * N)) *
            canonicalPathZ d ⟨2 * k + 1, hodd_lt⟩ := by
        rw [show (⟨2 * (k + 1) - 1, by omega⟩ : Fin (n - 1)) = ⟨2 * k + 1, hodd_lt⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨k + 1 - 1, by omega⟩ : Fin (n / 2)) = ⟨k, by omega⟩ from Fin.ext rfl]
        linear_combination canonicalPathZ d ⟨2 * k + 1, hodd_lt⟩ *
          (h_odd_coeff ⟨k, by omega⟩ hodd_lt).1
      rw [hL_eq, canonicalPathZ_odd hodd_lt]; by_cases hR : 2 * (k + 1) < n - 1
      · simp only [hR, ↓reduceDIte]
        have hR_lt : 2 * k + 2 < n - 1 := by omega
        have hR_eq : d ⟨2 * (k + 1), hR⟩ * canonicalPathZ d ⟨2 * (k + 1), hR⟩ *
              pathUnitY n d ⟨k + 1, by omega⟩ =
            (d ⟨0, by omega⟩ / (pathMu n d ⟨k + 1, hrlt⟩ * N)) *
              canonicalPathZ d ⟨2 * k + 2, hR_lt⟩ := by
          rw [show (⟨2 * (k + 1), hR⟩ : Fin (n - 1)) = ⟨2 * k + 2, hR_lt⟩ from
            Fin.ext (by dsimp; omega)]
          linear_combination canonicalPathZ d ⟨2 * k + 2, hR_lt⟩ *
            (h_even_coeff ⟨k + 1, by omega⟩).1
        rw [hR_eq, canonicalPathZ_even_succ hR_lt, pathUnitX_apply, ← mul_add, ← add_div]
        exact h_alg hμ hN.ne' hM.ne' (by
          have := sum_sq_prefixPathMu_succ n d (k + 1) (by omega)
          linear_combination N ^ 2 * this)
      · simp only [hR, ↓reduceDIte, add_zero, pathUnitX_apply]
        have hnu_full : ‖WithLp.toLp 2 (prefixPathNu n d (k + 1) (by omega))‖ ^ 2 = N ^ 2 :=
          norm_sq_prefixPathNu_of_eq_len (by omega) (by omega) d
        have hmu_full : ‖WithLp.toLp 2 (prefixPathMu n d (k + 1) (by omega))‖ ^ 2 +
            (pathMu n d ⟨k + 1, hrlt⟩) ^ 2 = M ^ 2 := by
          rw [← sum_sq_prefixPathMu_succ n d (k + 1) (by omega)]
          exact norm_sq_prefixPathMu_of_eq_len (by omega) (by omega) d
        exact h_alg hμ hN.ne' hM.ne' (by linear_combination M ^ 2 * hnu_full - N ^ 2 * hmu_full)
  · ext ⟨cval, hclt⟩; rw [pathTMatrix_transpose_mulVec_apply]
    have hν := (pathNu_pos hd ⟨cval, hclt⟩).ne'
    have hL_eq : d ⟨2 * cval, by omega⟩ * canonicalPathZ d ⟨2 * cval, by omega⟩ *
          pathUnitX n d ⟨cval, by omega⟩ =
        (d ⟨0, by omega⟩ / (pathNu n d ⟨cval, hclt⟩ * M)) *
          canonicalPathZ d ⟨2 * cval, by omega⟩ := by
      linear_combination canonicalPathZ d ⟨2 * cval, by omega⟩ * (h_even_coeff ⟨cval, hclt⟩).2
    rw [hL_eq]; by_cases hR : 2 * cval + 1 < n - 1
    · simp only [hR, ↓reduceDIte]
      have hR_eq : d ⟨2 * cval + 1, hR⟩ * canonicalPathZ d ⟨2 * cval + 1, hR⟩ *
            pathUnitX n d ⟨cval + 1, by omega⟩ =
          (d ⟨0, by omega⟩ / (pathNu n d ⟨cval, hclt⟩ * M)) *
            canonicalPathZ d ⟨2 * cval + 1, hR⟩ := by
        linear_combination canonicalPathZ d ⟨2 * cval + 1, hR⟩ * (h_odd_coeff ⟨cval, hclt⟩ hR).2
      rw [hR_eq, canonicalPathZ_odd hR, pathUnitY_apply]; cases cval with
      | zero =>
        rw [show (⟨2 * 0, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ from rfl,
          canonicalPathZ_zero hn d, sum_sq_prefixPathNu_one hn d,
          sum_sq_prefixPathMu_one (by omega) d, pathNu_zero hn]
        change (d ⟨0, _⟩ / (1 * M)) * (N / (d ⟨0, _⟩ * M)) +
          (d ⟨0, _⟩ / (1 * M)) * ((1 * M ^ 2 - 1 * N ^ 2) / (d ⟨0, _⟩ * M * N)) = 1 / N
        field_simp [hd0.ne', hM.ne', hN.ne']; ring
      | succ k =>
        rw [show (⟨2 * (k + 1), by omega⟩ : Fin (n - 1)) = ⟨2 * k + 2, by omega⟩ from
          Fin.ext (by dsimp; omega), canonicalPathZ_even_succ (by omega), ← mul_add, ← add_div]
        have hden : d ⟨0, by omega⟩ * ‖WithLp.toLp 2 (pathMu n d)‖ *
            ‖WithLp.toLp 2 (pathNu n d)‖ = d ⟨0, by omega⟩ * N * M := by ring
        rw [hden]
        exact h_alg hν hM.ne' hN.ne' (by
          have hnu := sum_sq_prefixPathNu_succ n d (k + 1) (by omega)
          have h12 : (‖WithLp.toLp 2 (prefixPathMu n d (k + 2) (by omega))‖ : ℝ) =
            ‖WithLp.toLp 2 (prefixPathMu n d (k + 1 + 1) (by omega))‖ := rfl
          rw [h12]; change _ * N ^ 2 - _ * M ^ 2 + (_ * M ^ 2 - _ * N ^ 2) = _
          linear_combination M ^ 2 * hnu)
    · simp only [hR, ↓reduceDIte, add_zero, pathUnitY_apply]; cases cval with
      | zero =>
        have hM1 : M ^ 2 = 1 := (norm_sq_prefixPathMu_of_eq_len (by omega) (by omega) d).symm.trans
          (sum_sq_prefixPathMu_one (by omega) d)
        have hN1 : N ^ 2 = 1 := (norm_sq_prefixPathNu_of_eq_len (by omega) (by omega) d).symm.trans
          (sum_sq_prefixPathNu_one hn d)
        rw [show (⟨2 * 0, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ from rfl,
          canonicalPathZ_zero hn d, pathNu_zero hn]
        change (d ⟨0, _⟩ / (1 * M)) * (N / (d ⟨0, _⟩ * M)) = 1 / N
        field_simp [hd0.ne', hM.ne', hN.ne']; linarith [hM1, hN1]
      | succ k =>
        rw [show (⟨2 * (k + 1), by omega⟩ : Fin (n - 1)) = ⟨2 * k + 2, by omega⟩ from
          Fin.ext (by dsimp; omega), canonicalPathZ_even_succ (by omega)]
        have hden : d ⟨0, by omega⟩ * ‖WithLp.toLp 2 (pathMu n d)‖ *
            ‖WithLp.toLp 2 (pathNu n d)‖ = d ⟨0, by omega⟩ * N * M := by ring
        rw [hden]
        have hmu_full : ‖WithLp.toLp 2 (prefixPathMu n d (k + 2) (by omega))‖ ^ 2 = M ^ 2 :=
          norm_sq_prefixPathMu_of_eq_len (by omega) (by omega) d
        have hnu_full : ‖WithLp.toLp 2 (prefixPathNu n d (k + 1) (by omega))‖ ^ 2 +
            (pathNu n d ⟨k + 1, hclt⟩) ^ 2 = N ^ 2 := by
          rw [← sum_sq_prefixPathNu_succ n d (k + 1) (by omega)]
          exact norm_sq_prefixPathNu_of_eq_len (by omega) (by omega) d
        exact h_alg hν hM.ne' hN.ne' (by
          change _ * N ^ 2 - _ * M ^ 2 = _
          linear_combination N ^ 2 * hmu_full - M ^ 2 * hnu_full)

/-- Uniqueness of the solution to `T(z) *ᵥ y = x` and `T(z)ᵀ *ᵥ x = y`. -/
theorem eq_canonicalPathZ_of_solves_system {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (h1 : pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d)
    (h2 : (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d) : z = canonicalPathZ d := by
  obtain ⟨hc1, hc2⟩ := canonicalPathZ_solves_system hn hd
  have hrec : ∀ m : ℕ, (hm : m < n - 1) → z ⟨m, hm⟩ = canonicalPathZ d ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero =>
      intro hm; have e1 := congrFun h1 ⟨0, by omega⟩; have e2 := congrFun hc1 ⟨0, by omega⟩
      rw [pathTMatrix_mulVec_apply] at e1 e2
      simp only [lt_self_iff_false, ↓reduceDIte, hm, zero_add] at e1 e2
      exact mul_right_cancel₀ (mul_pos (hd _) (pathUnitY_pos hn hd _)).ne' (by linarith)
    | succ m ih =>
      intro hm; have hprev := ih (by omega); rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have e1 := congrFun h2 ⟨k, by omega⟩; have e2 := congrFun hc2 ⟨k, by omega⟩
        rw [pathTMatrix_transpose_mulVec_apply] at e1 e2; have hlt : 2 * k + 1 < n - 1 := by omega
        simp only [hlt, ↓reduceDIte] at e1 e2
        rw [show (⟨2 * k, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨2 * k + 1, hlt⟩ : Fin (n - 1)) = ⟨m + 1, hm⟩ from Fin.ext (by dsimp; omega)]
          at e1 e2
        rw [hprev] at e1; exact mul_right_cancel₀
          (mul_pos (hd ⟨m + 1, hm⟩) (pathUnitX_pos (by omega) hd ⟨k + 1, by omega⟩)).ne'
          (by linarith)
      · have e1 := congrFun h1 ⟨k + 1, by omega⟩; have e2 := congrFun hc1 ⟨k + 1, by omega⟩
        rw [pathTMatrix_mulVec_apply] at e1 e2; have hlt : 2 * (k + 1) < n - 1 := by omega
        simp only [Nat.succ_pos k, hlt, ↓reduceDIte] at e1 e2
        rw [show (⟨2 * (k + 1) - 1, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ from
          Fin.ext (by dsimp; omega), show (⟨2 * (k + 1), hlt⟩ : Fin (n - 1)) = ⟨m + 1, hm⟩ from
          Fin.ext (by dsimp; omega)] at e1 e2
        rw [hprev] at e1; exact mul_right_cancel₀
          (mul_pos (hd ⟨m + 1, hm⟩) (pathUnitY_pos hn hd ⟨k + 1, by omega⟩)).ne' (by linarith)
  ext i; exact hrec i.1 i.2

private lemma scale_eq_one_of_scaled_singular {m : ℕ} (hm : 2 ≤ m) {f u : Fin (m - 1) → ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h1 : pathTMatrix m f u *ᵥ (β • pathUnitY m f) = α • pathUnitX m f)
    (h2 : (pathTMatrix m f u)ᵀ *ᵥ (α • pathUnitX m f) = β • pathUnitY m f) :
    pathTMatrix m f u *ᵥ pathUnitY m f = pathUnitX m f ∧
    (pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f = pathUnitY m f := by
  have hT1 : pathTMatrix m f u *ᵥ pathUnitY m f = (α / β) • pathUnitX m f := by
    rw [mulVec_smul] at h1
    simpa [smul_smul, inv_mul_cancel₀ hβ.ne', div_eq_inv_mul, mul_comm] using congrArg (β⁻¹ • ·) h1
  have hT2 : (pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f = (β / α) • pathUnitY m f := by
    rw [mulVec_smul] at h2
    simpa [smul_smul, inv_mul_cancel₀ hα.ne', div_eq_inv_mul, mul_comm] using congrArg (α⁻¹ • ·) h2
  have hdot1 : pathUnitX m f ⬝ᵥ (pathTMatrix m f u *ᵥ pathUnitY m f) = α / β := by
    rw [hT1, dotProduct_smul, smul_eq_mul, pathUnitX_dotProduct_self (by omega), mul_one]
  have hdot2 : pathUnitY m f ⬝ᵥ ((pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f) = β / α := by
    rw [hT2, dotProduct_smul, smul_eq_mul, pathUnitY_dotProduct_self hm, mul_one]
  have hsymm : pathUnitX m f ⬝ᵥ (pathTMatrix m f u *ᵥ pathUnitY m f) =
      pathUnitY m f ⬝ᵥ ((pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hsq : α * α = β * β :=
    (div_eq_div_iff hβ.ne' hα.ne').mp (hdot1.symm.trans (hsymm.trans hdot2))
  have hab : α = β := (sq_eq_sq₀ hα.le hβ.le).mp (by linear_combination hsq)
  subst hab; rw [div_self hα.ne', one_smul] at hT1 hT2; exact ⟨hT1, hT2⟩

private lemma hasNoIsolatedZero_of_solves_system {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hsys1 : pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d)
    (hsys2 : (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d) : HasNoIsolatedZero z := by
  rw [hasNoIsolatedZero_iff]; refine ⟨fun h0 hz0 ↦ ?_, fun _ hze ↦ ?_, fun i hi ↦ ?_⟩
  · have e := congrFun hsys1 ⟨0, by omega⟩; rw [pathTMatrix_mulVec_apply] at e
    simp only [lt_self_iff_false, ↓reduceDIte, h0, zero_add, hz0, mul_zero, zero_mul] at e
    exact (pathUnitX_pos (by omega) hd ⟨0, by omega⟩).ne' e.symm
  · rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have e := congrFun hsys2 ⟨k, by omega⟩; rw [pathTMatrix_transpose_mulVec_apply] at e
      simp only [show ¬ (2 * k + 1 < n - 1) by omega, ↓reduceDIte, add_zero] at e
      rw [show (⟨2 * k, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from
        Fin.ext (by dsimp; omega), hze, mul_zero, zero_mul] at e
      exact (pathUnitY_pos hn hd ⟨k, by omega⟩).ne' e.symm
    · have e := congrFun hsys1 ⟨k + 1, by omega⟩; rw [pathTMatrix_mulVec_apply] at e
      simp only [Nat.succ_pos k, show ¬ (2 * (k + 1) < n - 1) by omega, ↓reduceDIte, add_zero] at e
      rw [show (⟨2 * (k + 1) - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from
        Fin.ext (by dsimp; omega), hze, mul_zero, zero_mul] at e
      exact (pathUnitX_pos (by omega) hd ⟨k + 1, by omega⟩).ne' e.symm
  · by_contra hboth; push Not at hboth; obtain ⟨h0, h1⟩ := hboth
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have e := congrFun hsys2 ⟨k, by omega⟩; rw [pathTMatrix_transpose_mulVec_apply] at e
      simp only [show 2 * k + 1 < n - 1 by omega, ↓reduceDIte] at e
      rw [show (⟨2 * k, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨2 * k + 1, by omega⟩ : Fin (n - 1)) = ⟨i + 1, hi⟩ from Fin.ext (by dsimp; omega),
        h0, h1] at e; simp only [mul_zero, zero_mul, zero_add] at e
      exact (pathUnitY_pos hn hd ⟨k, by omega⟩).ne' e.symm
    · have e := congrFun hsys1 ⟨k + 1, by omega⟩; rw [pathTMatrix_mulVec_apply] at e
      simp only [Nat.succ_pos k, show 2 * (k + 1) < n - 1 by omega, ↓reduceDIte] at e
      rw [show (⟨2 * (k + 1) - 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ from
        Fin.ext (by dsimp; omega), show (⟨2 * (k + 1), by omega⟩ : Fin (n - 1)) = ⟨i + 1, hi⟩ from
        Fin.ext (by dsimp; omega), h0, h1] at e; simp only [mul_zero, zero_mul, zero_add] at e
      exact (pathUnitX_pos (by omega) hd ⟨k + 1, by omega⟩).ne' e.symm

private lemma block_viable_of_scaled_unit {m : ℕ} (hm : 2 ≤ m) {f u : Fin (m - 1) → ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {vX : Fin ((m + 1) / 2) → ℝ} {vY : Fin (m / 2) → ℝ}
    (hvX : vX = α • pathUnitX m f) (hvY : vY = β • pathUnitY m f)
    (h1 : pathTMatrix m f u *ᵥ vY = vX) (h2 : (pathTMatrix m f u)ᵀ *ᵥ vX = vY) :
    pathTMatrix m f u *ᵥ pathUnitY m f = pathUnitX m f ∧
    (pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f = pathUnitY m f := by
  rw [hvX, hvY] at h1 h2; exact scale_eq_one_of_scaled_singular hm hα hβ h1 h2

/-- Any nonnegative vector `z` solving `T(d, z) *ᵥ y(d) = x(d)` and `T(d, z)ᵀ *ᵥ x(d) = y(d)` is
viable. -/
theorem isViable_of_solves_system {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hnn : ∀ i, 0 ≤ z i)
    (hsys1 : pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d)
    (hsys2 : (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d) : IsViable d z := by
  rw [isViable_iff]
  refine ⟨hnn, hasNoIsolatedZero_of_solves_system hn hd hsys1 hsys2, fun a b hab hbn hr ↦ ?_⟩
  have hM := pathMu_norm_pos (n := n) (by omega) d; have hN := pathNu_norm_pos hn d
  have hMk := pathMu_norm_pos (n := b - a + 2) (by omega) (blockWeights d a b hab hbn)
  have hNk := pathNu_norm_pos (n := b - a + 2) (by omega) (blockWeights d a b hab hbn)
  rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain rfl : a = 2 * t := by omega
    rw [blockTMatrix_def]
    refine block_viable_of_scaled_unit (by omega)
      (div_pos (mul_pos (pathMuAux_pos hd t) hMk) hM)
      (div_pos (mul_pos (pathNuAux_pos hd t) hNk) hN)
      (vX := fun r' ↦ pathUnitX n d ⟨t + r'.1, by omega⟩)
      (vY := fun c' ↦ pathUnitY n d ⟨t + c'.1, by omega⟩) ?_ ?_
      (by rw [← blockTMatrix_def]; ext r'
          exact (pathTMatrix_mulVec_block_even hab hbn hr _ r').symm.trans
            (congrFun hsys1 ⟨t + r'.1, by omega⟩))
      (by rw [← blockTMatrix_def]; ext c'
          exact (pathTMatrix_transpose_mulVec_block_even hab hbn hr _ c').symm.trans
            (congrFun hsys2 ⟨t + c'.1, by omega⟩))
    · ext r'; simp only [pathUnitX_apply, Pi.smul_apply, smul_eq_mul,
        congrFun (pathMu_block_even d hab hbn) r']
      field_simp [hM.ne', hMk.ne']
    · ext c'; simp only [pathUnitY_apply, Pi.smul_apply, smul_eq_mul,
        congrFun (pathNu_block_even d hab hbn) c']
      field_simp [hN.ne', hNk.ne']
  · subst ht; rw [blockTMatrix_def]
    refine block_viable_of_scaled_unit (by omega) (div_pos (mul_pos (pathNuAux_pos hd t) hMk) hN)
      (div_pos (mul_pos (pathMuAux_pos hd (t + 1)) hNk) hM)
      (vX := fun c' ↦ pathUnitY n d ⟨t + c'.1, by omega⟩)
      (vY := fun r' ↦ pathUnitX n d ⟨t + 1 + r'.1, by omega⟩) ?_ ?_
      (by rw [← blockTMatrix_def]; ext c'
          exact (pathTMatrix_transpose_mulVec_block_odd hab hbn hr _ c').symm.trans
            (congrFun hsys2 ⟨t + c'.1, by omega⟩))
      (by rw [← blockTMatrix_def]; ext r'
          exact (pathTMatrix_mulVec_block_odd hab hbn hr _ r').symm.trans
            (congrFun hsys1 ⟨t + 1 + r'.1, by omega⟩))
    · ext c'; simp only [pathUnitY_apply, pathUnitX_apply, Pi.smul_apply, smul_eq_mul,
        congrFun (pathNu_block_odd d hab hbn) c']; field_simp [hN.ne', hMk.ne']
    · ext r'; simp only [pathUnitX_apply, pathUnitY_apply, Pi.smul_apply, smul_eq_mul,
        congrFun (pathMu_block_odd d hab hbn) r']; field_simp [hM.ne', hNk.ne']

/-- For `2 ≤ n` and positive `d`, `canonicalPathZ d` is viable iff all its entries are
nonnegative. -/
theorem isViable_canonicalPathZ_iff_nonneg {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) : IsViable d (canonicalPathZ d) ↔ ∀ i, 0 ≤ canonicalPathZ d i :=
  ⟨fun h ↦ ((isViable_iff d _).mp h).1, fun hnn ↦
    have ⟨h1, h2⟩ := canonicalPathZ_solves_system hn hd
    isViable_of_solves_system hn hd hnn h1 h2⟩

/-- If `3 ≤ n`, `d > 0`, and `‖μ(d)‖ < ‖ν(d)‖`, then the second entry `canonicalPathZ d ⟨1, _⟩`
is strictly negative (so `canonicalPathZ d` is not viable). -/
theorem canonicalPathZ_one_neg_of_norm_pathNu_gt {n : ℕ} (hn : 3 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hlt : ‖WithLp.toLp 2 (pathMu n d)‖ < ‖WithLp.toLp 2 (pathNu n d)‖) :
    canonicalPathZ d ⟨1, by omega⟩ < 0 := by
  rw [canonicalPathZ_odd (n := n) (k := 0) (by omega) d, sum_sq_prefixPathNu_one (by omega) d,
    sum_sq_prefixPathMu_one (by omega) d, one_mul, one_mul]
  have hM := pathMu_norm_pos (by omega) d; have hN := pathNu_norm_pos (by omega) d
  refine div_neg_of_neg_of_pos ?_ (mul_pos (mul_pos (hd _) hM) hN); nlinarith

end CanonicalSolver

end Papers.arxiv_2409_04146
