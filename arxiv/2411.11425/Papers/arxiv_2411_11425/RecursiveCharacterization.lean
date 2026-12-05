module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.RecursiveKernel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recursive Characterization of Symmetric Two-Sided Markov Families

Formalization of Theorem 4.5 from Section 4 of Frank Redig and Berend van Tol,
*"Non-equilibrium steady states with a spatial Markov structure"* (`arXiv:2411.11425v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_11425.simplexKernelProd_eq_const_mul_of_factor_eq_on_Ioo`: on any open
  subinterval `(z₁, z₂)`, two local positive symmetric kernels giving the same single-site
  factorization have proportional multi-site product kernels on every `orderedSimplex n a b`.
* `Papers.arxiv_2411_11425.kernelFamilyOfG_eq_of_eq_one_on_Ioo`: uniqueness of `kernelFamilyOfG`
  across overlapping open subintervals `(z₁, z₂)` whenever their generated single-site densities
  coincide on `(z₁, z₂)`.
* `Papers.arxiv_2411_11425.exists_isTwoSidedMarkov_and_symmetric_iff`: repaired Theorem 4.5
  characterization of single-site densities `Λ₁` extending to a global symmetric two-sided spatial
  Markov family via local symmetric positive generating kernels `g` on every `(z₁, z₂) ⊂ (0, ∞)`
  with finite `n`-simplex integrals.

## Source correspondence & notes

* Section 4, Theorem 4.5 (`\label{thm:characterization_two-sided_symmetric}`, `main.tex`,
  lines 897–1024): `Papers.arxiv_2411_11425.exists_isTwoSidedMarkov_and_symmetric_iff` (the
  quantifier order `∀ z₁ z₂, a, b ∈ I_{z₁,z₂}, ∃ g` in `main.tex:907` is repaired to
  `∀ z₁ z₂, ∃ g, ∀ a b ∈ I_{z₁,z₂}`, and higher-order `n`-simplex integrability on `(z₁, z₂)`
  is included; refuting counterexamples for the un-repaired literal statement are formalized in
  `Papers/arxiv_2411_11425/RecursiveCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

/-! ### Private interval and boundary-coordinate helpers -/

private lemma ne_left_of_mem_uIoo'' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : a ≠ x :=
  fun h ↦ Set.left_notMem_uIoo (h ▸ hx)

private lemma ne_right_of_mem_uIoo'' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : x ≠ b :=
  fun h ↦ Set.right_notMem_uIoo (h ▸ hx)

private lemma exists_common_right_uIoo {a b x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.uIoo a b) (hx₂ : x₂ ∈ Set.uIoo a b) :
    ∃ y ∈ Set.uIoo a b, x₁ ∈ Set.uIoo a y ∧ x₂ ∈ Set.uIoo a y := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hx₁ hx₂ ⊢
    have hm1 : a < max x₁ x₂ := lt_of_lt_of_le hx₁.1 (le_max_left _ _)
    have hm2 : max x₁ x₂ < b := max_lt hx₁.2 hx₂.2
    refine ⟨(max x₁ x₂ + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Set.uIoo_of_lt (by linarith)]
      exact ⟨hx₁.1, by linarith [le_max_left x₁ x₂]⟩
    · rw [Set.uIoo_of_lt (by linarith)]
      exact ⟨hx₂.1, by linarith [le_max_right x₁ x₂]⟩
  · simp at hx₁
  · rw [Set.uIoo_of_gt hba] at hx₁ hx₂ ⊢
    have hm1 : b < min x₁ x₂ := lt_min hx₁.1 hx₂.1
    have hm2 : min x₁ x₂ < a := lt_of_le_of_lt (min_le_left _ _) hx₁.2
    refine ⟨(b + min x₁ x₂) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Set.uIoo_of_gt (by linarith)]
      exact ⟨by linarith [min_le_left x₁ x₂], hx₁.2⟩
    · rw [Set.uIoo_of_gt (by linarith)]
      exact ⟨by linarith [min_le_right x₁ x₂], hx₂.2⟩

private lemma boundaryCoord_strictMono_of_mem {n : ℕ} {a b : ℝ} (hab : a < b) {θ : Fin n → ℝ}
    (hθ : θ ∈ orderedSimplex n a b) : StrictMono (boundaryCoord a b θ) := by
  rw [mem_orderedSimplex_of_lt hab] at hθ
  intro i j hij
  rcases Nat.eq_zero_or_pos i.val with hi0 | hip
  · have hi' : i = 0 := Fin.ext hi0; subst hi'; rw [boundaryCoord_zero]
    by_cases hj : j.val = n + 1
    · have hj' : j = Fin.last (n + 1) := Fin.ext hj
      have hbl : boundaryCoord a b θ j = b := by rw [hj', boundaryCoord_last]
      rw [hbl]; exact hab
    · have hj0 : j.val ≠ 0 := by omega
      have hbj : boundaryCoord a b θ j = θ ⟨j.val - 1, by omega⟩ := by
        rw [boundaryCoord_def]; dsimp only; split_ifs <;> first | omega | rfl
      rw [hbj]; exact (hθ.1 _).1
  · have hi0 : i.val ≠ 0 := hip.ne'; have hi_lt : i.val ≠ n + 1 := by omega
    have hbi : boundaryCoord a b θ i = θ ⟨i.val - 1, by omega⟩ := by
      rw [boundaryCoord_def]; dsimp only; split_ifs <;> first | omega | rfl
    rw [hbi]
    by_cases hj : j.val = n + 1
    · have hj' : j = Fin.last (n + 1) := Fin.ext hj
      have hbl : boundaryCoord a b θ j = b := by rw [hj', boundaryCoord_last]
      rw [hbl]; exact (hθ.1 _).2
    · have hj0 : j.val ≠ 0 := by omega
      have hbj : boundaryCoord a b θ j = θ ⟨j.val - 1, by omega⟩ := by
        rw [boundaryCoord_def]; dsimp only; split_ifs <;> first | omega | rfl
      rw [hbj]; exact hθ.2 (Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega))

private lemma apply_eq_one_of_zero_idx {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (h0 : ∀ a b θ, Λ 0 a b θ = 1) {k : ℕ} (hk : k = 0) (a b : ℝ) (θ : Fin k → ℝ) :
    Λ k a b θ = 1 := by
  subst hk; exact h0 a b θ

private lemma simplexKernelProd_eq_g_of_zero_idx (g : ℝ → ℝ → ℝ) {k : ℕ} (hk : k = 0)
    (a b : ℝ) (θ : Fin k → ℝ) : simplexKernelProd g k a b θ = g a b := by
  subst hk; exact simplexKernelProd_zero g a b θ

/-! ### Gauge proportionality and agreement across overlapping intervals -/

/-- If two symmetric positive kernels `g₁, g₂` with positive prefactors `f₁, f₂` induce the same
single-site factorization on `Set.Ioo z₁ z₂`, then for every `n : ℕ` and distinct
`a, b ∈ Set.Ioo z₁ z₂`, `simplexKernelProd g₂ n a b` is a positive constant multiple of
`simplexKernelProd g₁ n a b` on `orderedSimplex n a b`. -/
theorem simplexKernelProd_eq_const_mul_of_factor_eq_on_Ioo
    {g₁ g₂ f₁ f₂ : ℝ → ℝ → ℝ} {z₁ z₂ : ℝ} (_hz : z₁ < z₂)
    (hsym₁ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → g₁ u v = g₁ v u)
    (hsym₂ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → g₂ u v = g₂ v u)
    (hpos₁ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → 0 < g₁ u v)
    (hpos₂ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → 0 < g₂ u v)
    (hf₁ : ∀ {a b}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → 0 < f₁ a b)
    (hf₂ : ∀ {a b}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → 0 < f₂ a b)
    (heq : ∀ {a b}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → ∀ x ∈ Set.uIoo a b,
      f₁ a b * g₁ b x * g₁ x a = f₂ a b * g₂ b x * g₂ x a)
    (n : ℕ) {a b : ℝ} (ha : a ∈ Set.Ioo z₁ z₂) (hb : b ∈ Set.Ioo z₁ z₂) (hab : a ≠ b) :
    ∃ C > 0, ∀ θ ∈ orderedSimplex n a b,
      simplexKernelProd g₂ n a b θ = C * simplexKernelProd g₁ n a b θ := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · refine ⟨g₂ a b / g₁ a b, div_pos (hpos₂ ha hb) (hpos₁ ha hb), fun θ _ ↦ ?_⟩
    simp only [simplexKernelProd_zero]; field_simp [(hpos₁ ha hb).ne']
  · have hlt_case : ∀ {a' b' : ℝ}, a' ∈ Set.Ioo z₁ z₂ → b' ∈ Set.Ioo z₁ z₂ → a' < b' →
        ∃ C > 0, ∀ θ ∈ orderedSimplex n a' b',
          simplexKernelProd g₂ n a' b' θ = C * simplexKernelProd g₁ n a' b' θ := by
      intro a' b' ha' hb' hlt
      let A₀ : ℝ := (z₁ + a') / 2
      have hA₀_mem : A₀ ∈ Set.Ioo z₁ z₂ :=
        ⟨by dsimp [A₀]; linarith [ha'.1], by dsimp [A₀]; linarith [ha'.1, ha'.2]⟩
      have hA₀_lt : A₀ < a' := by dsimp [A₀]; linarith [ha'.1]
      let r : ℝ → ℝ → ℝ := fun u v ↦ g₂ u v / g₁ u v
      let q : ℝ → ℝ → ℝ := fun u v ↦ f₂ u v / f₁ u v
      have hr_pos : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → 0 < r u v :=
        fun hu hv ↦ div_pos (hpos₂ hu hv) (hpos₁ hu hv)
      have hq_pos : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → u ≠ v → 0 < q u v :=
        fun hu hv huv ↦ div_pos (hf₂ hu hv huv) (hf₁ hu hv huv)
      have hqr : ∀ {u v x : ℝ}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → u ≠ v →
          x ∈ Set.uIoo u v → q u v * r v x * r x u = 1 := by
        intro u v x hu hv huv hx
        have hxI := Set.Ioo_subset_Ioo (le_inf hu.1.le hv.1.le) (sup_le hu.2.le hv.2.le) hx
        have h := heq hu hv huv x hx
        dsimp only [q, r]
        field_simp [(hf₁ hu hv huv).ne', (hpos₁ hv hxI).ne', (hpos₁ hxI hu).ne']
        linarith
      let α : ℝ → ℝ := fun x ↦ (r A₀ x)⁻¹
      let β : ℝ → ℝ := fun y ↦ (q A₀ y)⁻¹
      have hr_sep : ∀ {x y : ℝ}, A₀ < x → x < y → y < z₂ → r x y = α x * β y := by
        intro x y hAx hxy hyz
        have hxI : x ∈ Set.Ioo z₁ z₂ := ⟨lt_trans hA₀_mem.1 hAx, lt_trans hxy hyz⟩
        have hyI : y ∈ Set.Ioo z₁ z₂ := ⟨lt_trans hA₀_mem.1 (lt_trans hAx hxy), hyz⟩
        have hAy : A₀ < y := lt_trans hAx hxy
        have h1 := hqr hA₀_mem hyI hAy.ne (by rw [Set.uIoo_of_lt hAy]; exact ⟨hAx, hxy⟩)
        have hsym_r : r y x = r x y := by dsimp [r]; rw [hsym₁ hyI hxI, hsym₂ hyI hxI]
        have hsym_r2 : r x A₀ = r A₀ x := by
          dsimp [r]; rw [hsym₁ hxI hA₀_mem, hsym₂ hxI hA₀_mem]
        rw [hsym_r, hsym_r2] at h1
        have hqne : q A₀ y ≠ 0 := (hq_pos hA₀_mem hyI hAy.ne).ne'
        have hrne : r A₀ x ≠ 0 := (hr_pos hA₀_mem hxI).ne'
        dsimp only [α, β]; field_simp [hqne, hrne]; linarith
      let K : ℝ := (q a' b')⁻¹ / (α a' * β b')
      have hα_pos : ∀ {x}, x ∈ Set.Ioo z₁ z₂ → 0 < α x :=
        fun hx ↦ inv_pos.mpr (hr_pos hA₀_mem hx)
      have hβ_pos : ∀ {y}, y ∈ Set.Ioo z₁ z₂ → A₀ ≠ y → 0 < β y :=
        fun hy hAy ↦ inv_pos.mpr (hq_pos hA₀_mem hy hAy)
      have hK_pos : 0 < K := div_pos (inv_pos.mpr (hq_pos ha' hb' hlt.ne))
        (mul_pos (hα_pos ha') (hβ_pos hb' (lt_trans hA₀_lt hlt).ne))
      have hK_eq : ∀ {y : ℝ}, y ∈ Set.Ioo a' b' → α y * β y = K := fun {y} hy ↦ by
        have hyI : y ∈ Set.Ioo z₁ z₂ := ⟨lt_trans ha'.1 hy.1, lt_trans hy.2 hb'.2⟩
        have h1 := hqr ha' hb' hlt.ne (by rw [Set.uIoo_of_lt hlt]; exact hy)
        have hsym_r : r b' y = r y b' := by dsimp [r]; rw [hsym₁ hb' hyI, hsym₂ hb' hyI]
        have hsym_r2 : r y a' = r a' y := by dsimp [r]; rw [hsym₁ hyI ha', hsym₂ hyI ha']
        rw [hsym_r, hsym_r2, hr_sep hA₀_lt hy.1 hyI.2,
          hr_sep (lt_trans hA₀_lt hy.1) hy.2 hb'.2] at h1
        have hqne := (hq_pos ha' hb' hlt.ne).ne'
        have hαne := (hα_pos ha').ne'
        have hβne := (hβ_pos hb' (lt_trans hA₀_lt hlt).ne).ne'
        dsimp only [K]; field_simp [hqne, hαne, hβne]; linarith
      refine ⟨α a' * β b' * K ^ n, mul_pos (mul_pos (hα_pos ha') (hβ_pos hb'
        (lt_trans hA₀_lt hlt).ne)) (pow_pos hK_pos n), fun θ hθ ↦ ?_⟩
      have hsm := boundaryCoord_strictMono_of_mem hlt hθ
      have hprod_r : (∏ i : Fin (n + 1),
          r (boundaryCoord a' b' θ i.castSucc) (boundaryCoord a' b' θ i.succ)) =
          α a' * β b' * K ^ n := by
        have hsep : ∀ i : Fin (n + 1),
            r (boundaryCoord a' b' θ i.castSucc) (boundaryCoord a' b' θ i.succ) =
              α (boundaryCoord a' b' θ i.castSucc) * β (boundaryCoord a' b' θ i.succ) :=
          fun i ↦ by
            have h0 : boundaryCoord a' b' θ 0 = a' := boundaryCoord_zero a' b' θ
            have hl : boundaryCoord a' b' θ (Fin.last (n + 1)) = b' := boundaryCoord_last a' b' θ
            refine hr_sep ?_ (hsm (Fin.castSucc_lt_succ (i := i))) ?_
            · linarith [hsm.monotone (Fin.zero_le i.castSucc)]
            · linarith [hb'.2, hsm.monotone (Fin.le_last i.succ)]
        rw [Finset.prod_congr rfl fun i _ ↦ hsep i, Finset.prod_mul_distrib,
          Fin.prod_univ_succ, Fin.prod_univ_castSucc, Fin.castSucc_zero, boundaryCoord_zero,
          Fin.succ_last, boundaryCoord_last]
        have hshift : ∀ i : Fin n, boundaryCoord a' b' θ i.succ.castSucc = θ i := fun i ↦ by
          change boundaryCoord a' b' θ i.castSucc.succ = θ i
          exact boundaryCoord_succ_castSucc _ _ _ _
        simp_rw [hshift, boundaryCoord_succ_castSucc]
        calc (α a' * ∏ x : Fin n, α (θ x)) * ((∏ x : Fin n, β (θ x)) * β b')
            = α a' * β b' * ∏ i : Fin n, (α (θ i) * β (θ i)) := by
              rw [Finset.prod_mul_distrib]; ring
          _ = α a' * β b' * ∏ _ : Fin n, K := by
              congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
              exact hK_eq (((mem_orderedSimplex_of_lt hlt).mp hθ).1 i)
          _ = α a' * β b' * K ^ n := by simp
      have hprod_ratio : simplexKernelProd g₂ n a' b' θ / simplexKernelProd g₁ n a' b' θ =
          ∏ i : Fin (n + 1),
            r (boundaryCoord a' b' θ i.castSucc) (boundaryCoord a' b' θ i.succ) := by
        simp only [simplexKernelProd_def, r, Finset.prod_div_distrib]
      have hden_ne : simplexKernelProd g₁ n a' b' θ ≠ 0 := by
        rw [simplexKernelProd_def]
        exact Finset.prod_ne_zero_iff.mpr fun (i : Fin (n + 1)) _ ↦
          (hpos₁ (boundaryCoord_mem_Ioo_of_mem ha' hb' hθ i.castSucc)
            (boundaryCoord_mem_Ioo_of_mem ha' hb' hθ i.succ)).ne'
      rw [hprod_r, div_eq_iff hden_ne] at hprod_ratio; exact hprod_ratio
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_case ha hb hlt
    · obtain ⟨C, hC_pos, hC⟩ := hlt_case hb ha hgt
      refine ⟨C, hC_pos, fun θ hθ ↦ ?_⟩
      have hθ' : θ ∘ Fin.rev ∈ orderedSimplex n b a := orderedSimplex_comm_rev.mpr hθ
      rw [← simplexKernelProd_symm_on (S := Set.Ioo z₁ z₂) hsym₂
          (fun i ↦ boundaryCoord_mem_Ioo_of_mem ha hb hθ i),
        ← simplexKernelProd_symm_on (S := Set.Ioo z₁ z₂) hsym₁
          (fun i ↦ boundaryCoord_mem_Ioo_of_mem ha hb hθ i)]
      exact hC _ hθ'

/-- Two locally positive, symmetric, simplex-integrable generating kernels inducing the same
one-site density on `(z₁, z₂)` define identical `kernelFamilyOfG` families at all orders on
`(z₁, z₂)`. -/
theorem kernelFamilyOfG_eq_of_eq_one_on_Ioo {g₁ g₂ : ℝ → ℝ → ℝ}
    {z₁ z₂ : ℝ} (hz : z₁ < z₂)
    (hsym₁ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → g₁ u v = g₁ v u)
    (hsym₂ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → g₂ u v = g₂ v u)
    (hpos₁ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → 0 < g₁ u v)
    (hpos₂ : ∀ {u v}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → 0 < g₂ u v)
    (hint₁ : ∀ n, 1 ≤ n → ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
      IntegrableOn (simplexKernelProd g₁ n a b) (orderedSimplex n a b) volume)
    (hint₂ : ∀ n, 1 ≤ n → ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
      IntegrableOn (simplexKernelProd g₂ n a b) (orderedSimplex n a b) volume)
    (heq : ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → ∀ x ∈ Set.uIoo a b,
      (simplexPartition g₁ 1 a b)⁻¹ * g₁ b x * g₁ x a =
        (simplexPartition g₂ 1 a b)⁻¹ * g₂ b x * g₂ x a) :
    ∀ n {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → ∀ θ : Fin n → ℝ,
      kernelFamilyOfG g₁ n a b θ = kernelFamilyOfG g₂ n a b θ := by
  intro n a b ha hb hab θ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hf₁ : ∀ {u v : ℝ}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → u ≠ v →
        0 < (simplexPartition g₁ 1 u v)⁻¹ := fun hu hv huv ↦
      inv_pos.mpr (simplexPartition_pos hpos₁ Set.Subset.rfl hu hv huv (hint₁ 1 le_rfl hu hv huv))
    have hf₂ : ∀ {u v : ℝ}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → u ≠ v →
        0 < (simplexPartition g₂ 1 u v)⁻¹ := fun hu hv huv ↦
      inv_pos.mpr (simplexPartition_pos hpos₂ Set.Subset.rfl hu hv huv (hint₂ 1 le_rfl hu hv huv))
    obtain ⟨C, hC_pos, hC⟩ := simplexKernelProd_eq_const_mul_of_factor_eq_on_Ioo hz hsym₁ hsym₂
      hpos₁ hpos₂ hf₁ hf₂ heq n ha hb hab
    have hZ1 := simplexPartition_pos hpos₁ Set.Subset.rfl ha hb hab (hint₁ n hn ha hb hab)
    have hZ2 : simplexPartition g₂ n a b = C * simplexPartition g₁ n a b := by
      rw [simplexPartition_def, simplexPartition_def,
        setIntegral_congr_fun (measurableSet_orderedSimplex n a b) hC, integral_const_mul]
    by_cases hθ : θ ∈ orderedSimplex n a b
    · rw [kernelFamilyOfG_of_mem g₁ hn hθ, kernelFamilyOfG_of_mem g₂ hn hθ, hZ2, hC θ hθ]
      field_simp [hC_pos.ne', hZ1.ne']
    · rw [kernelFamilyOfG_of_notMem g₁ hn hθ, kernelFamilyOfG_of_notMem g₂ hn hθ]

/-! ### Forward extraction (`1 → 2`) and measurable glue (`2 → 1`) for Theorem 4.5 -/

private lemma one_to_generating_of_isTwoSidedMarkov
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hM : IsTwoSidedMarkov Λ)
    (hSym : IsSymmetricFamily Λ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ < z₂) :
    ∃ g : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry g) ∧
      (∀ u v, g u v = g v u) ∧
      (∀ u v, 0 < g u v) ∧
      (∀ n, 1 ≤ n → ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
        IntegrableOn (simplexKernelProd g n a b) (orderedSimplex n a b) volume) ∧
      (∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → ∀ x,
        Λ 1 a b (fun _ ↦ x) = (Set.uIoo a b).indicator
          (fun y ↦ (∫ t in Set.uIoo a b, g b t * g t a)⁻¹ * g b y * g y a) x) := by
  have hz₂ : 0 < z₂ := lt_trans hz₁ hz
  have hΛ := hM.isSiteDensityFamily
  obtain ⟨f₀, g₀, h₀, _hf₀m, hg₀m, hh₀m, hf₀_sym, hg₀_sym, hf₀_pos, hg₀_pos, hh₀_pos, hfac⟩ :=
    hM.exists_local_symmetric_factorization hSym hz₁ hz₂ hz.le
  let p : ℝ → ℝ := fun x ↦ (z₁ + x) / 2
  have hp_meas : Measurable p := (measurable_const.add measurable_id).div_const 2
  let c : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo z₁ z₂ then h₀ x (p x) / g₀ (p x) x else 1
  have hc_meas : Measurable c := Measurable.ite measurableSet_Ioo
    ((hh₀m.comp (measurable_id.prodMk hp_meas)).div (hg₀m.comp (hp_meas.prodMk measurable_id)))
    measurable_const
  have hc_pos : ∀ x, 0 < c x := fun x ↦ by
    dsimp [c]; split_ifs
    · exact div_pos (hh₀_pos _ _) (hg₀_pos _ _)
    · exact zero_lt_one
  have hc_eq : ∀ {a x : ℝ}, a ∈ Set.Ioo z₁ z₂ → x ∈ Set.Ioo z₁ z₂ → a ≠ x →
      h₀ x a = c x * g₀ a x := fun {a x} ha hx hax ↦ by
    have hpI : p x ∈ Set.Ioo z₁ z₂ :=
      ⟨by dsimp [p]; linarith [hx.1], by dsimp [p]; linarith [hx.2]⟩
    have hpx_lt : p x < x := by dsimp [p]; linarith [hx.1]
    have h_opp : ∀ {u v : ℝ}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → x ∈ Set.uIoo u v →
        h₀ x u / g₀ u x = h₀ x v / g₀ v x := fun {u v} hu hv hxu ↦ by
      have huv : u ≠ v := by rintro rfl; simp at hxu
      have h1 := hfac hu hv huv x
      have h2 := hfac hv hu huv.symm x
      have hsym1 : Λ 1 u v (fun _ ↦ x) = Λ 1 v u (fun _ ↦ x) := by
        simpa [Function.comp_def] using hSym.apply le_rfl (lt_trans hz₁ hu.1) (lt_trans hz₁ hv.1)
          huv (θ := fun _ ↦ x) (fun _ ↦ hxu)
      rw [h1, h2, Set.indicator_of_mem hxu, Set.indicator_of_mem (Set.uIoo_comm u v ▸ hxu),
        hf₀_sym u v] at hsym1
      have hmul : g₀ v x * h₀ x u = g₀ u x * h₀ x v := by
        apply mul_left_cancel₀ (hf₀_pos v u).ne'; linarith
      rw [div_eq_div_iff (hg₀_pos u x).ne' (hg₀_pos v x).ne']; linarith
    have hratio : h₀ x a / g₀ a x = h₀ x (p x) / g₀ (p x) x := by
      rcases lt_or_gt_of_ne hax with hlt | hgt
      · let q := (x + z₂) / 2
        have hqI : q ∈ Set.Ioo z₁ z₂ :=
          ⟨by dsimp [q]; linarith [hx.1], by dsimp [q]; linarith [hx.2]⟩
        have hxq : x < q := by dsimp [q]; linarith [hx.2]
        have hx1 : x ∈ Set.uIoo a q := by rw [Set.uIoo_of_lt (hlt.trans hxq)]; exact ⟨hlt, hxq⟩
        have hx2 : x ∈ Set.uIoo (p x) q := by
          rw [Set.uIoo_of_lt (hpx_lt.trans hxq)]; exact ⟨hpx_lt, hxq⟩
        exact (h_opp ha hqI hx1).trans (h_opp hpI hqI hx2).symm
      · have hx1 : x ∈ Set.uIoo (p x) a := by
          rw [Set.uIoo_of_lt (hpx_lt.trans hgt)]; exact ⟨hpx_lt, hgt⟩
        exact (h_opp hpI ha hx1).symm
    have hcx : c x = h₀ x (p x) / g₀ (p x) x := by
      dsimp only [c]; split_ifs; rfl
    rw [hcx, ← hratio, div_mul_cancel₀ _ (hg₀_pos a x).ne']
  let g : ℝ → ℝ → ℝ := fun u v ↦ Real.sqrt (c u * c v) * g₀ u v
  let f : ℝ → ℝ → ℝ := fun u v ↦ f₀ u v / Real.sqrt (c u * c v)
  have hg_meas : Measurable (Function.uncurry g) :=
    (Real.continuous_sqrt.measurable.comp
      ((hc_meas.comp measurable_fst).mul (hc_meas.comp measurable_snd))).mul hg₀m
  have hg_sym : ∀ u v, g u v = g v u := fun u v ↦ by
    dsimp only [g]; rw [mul_comm (c u) (c v), hg₀_sym u v]
  have hg_pos : ∀ u v, 0 < g u v := fun u v ↦
    mul_pos (Real.sqrt_pos.mpr (mul_pos (hc_pos u) (hc_pos v))) (hg₀_pos u v)
  have h1_form : ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → ∀ x,
      Λ 1 a b (fun _ ↦ x) = (Set.uIoo a b).indicator (fun y ↦ f a b * g b y * g y a) x := by
    intro a b ha hb hab x; rw [hfac ha hb hab x]
    by_cases hx : x ∈ Set.uIoo a b
    · have hxI := Set.Ioo_subset_Ioo (le_inf ha.1.le hb.1.le) (sup_le ha.2.le hb.2.le) hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      dsimp only [f, g]
      rw [hc_eq ha hxI (ne_left_of_mem_uIoo'' hx), hg₀_sym x a]
      have hsq : Real.sqrt (c b * c x) * Real.sqrt (c x * c a) =
          c x * Real.sqrt (c a * c b) := by
        rw [← Real.sqrt_mul (mul_nonneg (hc_pos b).le (hc_pos x).le),
          show (c b * c x) * (c x * c a) = (c x) ^ 2 * (c a * c b) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc_pos x).le]
      have hne : Real.sqrt (c a * c b) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos (hc_pos a) (hc_pos b))).ne'
      calc f₀ a b * g₀ b x * (c x * g₀ a x)
          = (f₀ a b / Real.sqrt (c a * c b)) * (c x * Real.sqrt (c a * c b)) *
              (g₀ b x * g₀ a x) := by field_simp [hne]
        _ = f₀ a b / Real.sqrt (c a * c b) * (Real.sqrt (c b * c x) * g₀ b x) *
              (Real.sqrt (c x * c a) * g₀ a x) := by rw [← hsq]; ring
    · simp [Set.indicator_of_notMem hx]
  have hnorm : ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
      f a b = (∫ t in Set.uIoo a b, g b t * g t a)⁻¹ := fun {a b} ha hb hab ↦ by
    have h1 := hΛ.isOneSiteDensity.integral_eq_one (lt_trans hz₁ ha.1) (lt_trans hz₁ hb.1) hab
    have hfun : (fun x ↦ Λ 1 a b (fun _ ↦ x)) =
        (Set.uIoo a b).indicator (fun y ↦ f a b * (g b y * g y a)) := by
      ext x; rw [h1_form ha hb hab x]; simp only [mul_assoc]
    rw [hfun, Set.uIoo, integral_indicator measurableSet_Ioo, integral_const_mul,
      ← Set.uIoo] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hprod_ind : ∀ n, 1 ≤ n → ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
      ∃ C > 0, ∀ θ ∈ orderedSimplex n a b,
        Λ n a b θ = C * simplexKernelProd g n a b θ := by
    intro n; induction n with
    | zero => intro hn; omega
    | succ k ih =>
      rcases k with _ | m
      · intro _ a b ha hb hab
        refine ⟨f a b, div_pos (hf₀_pos a b)
          (Real.sqrt_pos.mpr (mul_pos (hc_pos a) (hc_pos b))), fun θ hθ ↦ ?_⟩
        have hθ0 : θ = fun _ ↦ θ 0 := funext fun i ↦ congrArg θ (Fin.ext (by omega))
        conv_lhs => rw [hθ0]
        rw [h1_form ha hb hab (θ 0), Set.indicator_of_mem ((mem_orderedSimplex.mp hθ).1 0),
          simplexKernelProd_one, hg_sym a (θ 0), hg_sym (θ 0) b]; ring
      · intro _ a b ha hb hab
        have hpos_m : 1 ≤ m + 1 := Nat.succ_pos m
        let H : (Fin (m + 2) → ℝ) → ℝ :=
          fun θ ↦ Λ (m + 2) a b θ / simplexKernelProd g (m + 2) a b θ
        let j0 : Fin (m + 2) := ⟨0, Nat.succ_pos (m + 1)⟩
        let jl : Fin (m + 2) := Fin.last (m + 1)
        have hL_dep : ∀ {x : ℝ}, x ∈ Set.uIoo a b → ∃ Lx : ℝ, ∀ {θ : Fin (m + 2) → ℝ},
            θ ∈ orderedSimplex (m + 2) a b → θ j0 = x → H θ = Lx := fun {x} hx ↦ by
          have hxI := Set.Ioo_subset_Ioo (le_inf ha.1.le hb.1.le) (sup_le ha.2.le hb.2.le) hx
          have hxb := ne_right_of_mem_uIoo'' hx
          obtain ⟨C, _, hC⟩ := ih hpos_m hxI hb hxb
          refine ⟨siteMarginal Λ (m + 2) j0 a b x * C / g a x, fun {θ} hθ hθ0 ↦ ?_⟩
          have hm1 := hM.hasTwoSidedMarkovEq.apply j0 (lt_trans hz₁ ha.1)
            (lt_trans hz₁ hb.1) hab (fun i ↦ (mem_orderedSimplex.mp hθ).1 i)
          rw [hΛ.zero_apply, mul_one, hθ0] at hm1
          change Λ (m + 2) a b θ =
            siteMarginal Λ (m + 2) j0 a b x * Λ (m + 1) x b (suffixTuple j0 θ) at hm1
          have hsuf := ((mem_orderedSimplex_iff_prefix_suffix j0).mp hθ).2.2
          change suffixTuple j0 θ ∈ orderedSimplex (m + 1) (θ j0) b at hsuf
          rw [hθ0] at hsuf
          have hK0 : simplexKernelProd g j0.val a (θ j0) (prefixTuple j0 θ) = g a x := by
            rw [hθ0]; exact simplexKernelProd_zero g a x (prefixTuple j0 θ)
          have hK := simplexKernelProd_factor_at_site g j0 a b θ
          rw [hK0, hθ0] at hK
          change simplexKernelProd g (m + 2) a b θ =
            g a x * simplexKernelProd g (m + 1) x b (suffixTuple j0 θ) at hK
          dsimp only [H]; rw [hm1, hC _ hsuf, hK]
          have hKs : simplexKernelProd g (m + 1) x b (suffixTuple j0 θ) ≠ 0 := by
            rw [simplexKernelProd_def]
            exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (hg_pos _ _).ne'
          field_simp [hKs, (hg_pos a x).ne']
        have hR_dep : ∀ {y : ℝ}, y ∈ Set.uIoo a b → ∃ Ry : ℝ, ∀ {θ : Fin (m + 2) → ℝ},
            θ ∈ orderedSimplex (m + 2) a b → θ jl = y → H θ = Ry := fun {y} hy ↦ by
          have hyI := Set.Ioo_subset_Ioo (le_inf ha.1.le hb.1.le) (sup_le ha.2.le hb.2.le) hy
          have hay := ne_left_of_mem_uIoo'' hy
          obtain ⟨C, _, hC⟩ := ih hpos_m ha hyI hay
          refine ⟨siteMarginal Λ (m + 2) jl a b y * C / g y b, fun {θ} hθ hθl ↦ ?_⟩
          have hm1 := hM.hasTwoSidedMarkovEq.apply jl (lt_trans hz₁ ha.1)
            (lt_trans hz₁ hb.1) hab (fun i ↦ (mem_orderedSimplex.mp hθ).1 i)
          have h0 : Λ (m + 2 - 1 - jl.val) (θ jl) b (suffixTuple jl θ) = 1 :=
            apply_eq_one_of_zero_idx hΛ.zero_apply (by simp [jl]) _ _ _
          rw [h0, mul_one, hθl] at hm1
          change Λ (m + 2) a b θ =
            siteMarginal Λ (m + 2) jl a b y * Λ (m + 1) a y (prefixTuple jl θ) at hm1
          have hpre := ((mem_orderedSimplex_iff_prefix_suffix jl).mp hθ).2.1
          change prefixTuple jl θ ∈ orderedSimplex (m + 1) a (θ jl) at hpre
          rw [hθl] at hpre
          have hK0 : simplexKernelProd g (m + 2 - 1 - jl.val) (θ jl) b (suffixTuple jl θ) =
              g y b := by
            rw [hθl]
            exact simplexKernelProd_eq_g_of_zero_idx g (by simp [jl]) _ _ _
          have hK := simplexKernelProd_factor_at_site g jl a b θ
          rw [hK0, hθl] at hK
          change simplexKernelProd g (m + 2) a b θ =
            simplexKernelProd g (m + 1) a y (prefixTuple jl θ) * g y b at hK
          dsimp only [H]; rw [hm1, hC _ hpre, hK]
          have hKp : simplexKernelProd g (m + 1) a y (prefixTuple jl θ) ≠ 0 := by
            rw [simplexKernelProd_def]
            exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (hg_pos _ _).ne'
          field_simp [hKp, (hg_pos y b).ne']
        have hbridge : ∀ {x y : ℝ}, y ∈ Set.uIoo a b → x ∈ Set.uIoo a y →
            ∃ θ ∈ orderedSimplex (m + 2) a b, θ j0 = x ∧ θ jl = y := fun {x y} hy hx ↦ by
          obtain ⟨mid, hmid⟩ := orderedSimplex_nonempty m (ne_right_of_mem_uIoo'' hx)
          let θ : Fin (m + 2) → ℝ := fun i ↦
            if h0 : i.val = 0 then x else if hl : i.val = m + 1 then y
            else mid ⟨i.val - 1, by omega⟩
          refine ⟨θ, ?_, by simp [θ, j0], by simp [θ, jl]⟩
          have hmono_glue : ∀ (rel : ℝ → ℝ → Prop),
              (∀ {u v w}, rel u v → rel v w → rel u w) →
              rel x y → (∀ r : Fin m, rel x (mid r) ∧ rel (mid r) y) →
              (∀ r₁ r₂ : Fin m, r₁ < r₂ → rel (mid r₁) (mid r₂)) →
              ∀ i j : Fin (m + 2), i < j → rel (θ i) (θ j) := by
            intro rel _htr _hxy hmid_bd hmid_ord i j hij
            rcases Nat.eq_zero_or_pos i.val with hi0 | hip
            · have hi_eq : θ i = x := by dsimp [θ]; simp [hi0]
              rw [hi_eq]
              by_cases hj : j.val = m + 1
              · have hj_eq : θ j = y := by dsimp [θ]; simp [hj]
                rwa [hj_eq]
              · have hj0 : j.val ≠ 0 := by omega
                have hj_eq : θ j = mid ⟨j.val - 1, by omega⟩ := by
                  dsimp [θ]; simp [hj0, hj]
                rw [hj_eq]; exact (hmid_bd _).1
            · have hi0 : i.val ≠ 0 := hip.ne'; have hil : i.val ≠ m + 1 := by omega
              have hj0 : j.val ≠ 0 := by omega
              have hi_eq : θ i = mid ⟨i.val - 1, by omega⟩ := by dsimp [θ]; simp [hi0, hil]
              rw [hi_eq]
              by_cases hj : j.val = m + 1
              · have hj_eq : θ j = y := by dsimp [θ]; simp [hj]
                rw [hj_eq]; exact (hmid_bd _).2
              · have hj_eq : θ j = mid ⟨j.val - 1, by omega⟩ := by dsimp [θ]; simp [hj0, hj]
                rw [hj_eq]
                exact hmid_ord _ _ (Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega))
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · rw [Set.uIoo_of_lt hlt] at hy; rw [Set.uIoo_of_lt hy.1] at hx
            rw [mem_orderedSimplex_of_lt hx.2] at hmid
            rw [mem_orderedSimplex_of_lt hlt]
            refine ⟨fun i ↦ ?_, hmono_glue (· < ·) lt_trans hx.2 (fun r ↦ hmid.1 r)
              (fun r₁ r₂ hr ↦ hmid.2 hr)⟩
            dsimp [θ]; split_ifs
            · exact ⟨hx.1, hx.2.trans hy.2⟩
            · exact ⟨hx.1.trans hx.2, hy.2⟩
            · exact ⟨hx.1.trans (hmid.1 _).1, (hmid.1 _).2.trans hy.2⟩
          · rw [Set.uIoo_of_gt hgt] at hy; rw [Set.uIoo_of_gt hy.2] at hx
            rw [mem_orderedSimplex_of_gt hx.1] at hmid
            rw [mem_orderedSimplex_of_gt hgt]
            refine ⟨fun i ↦ ?_, hmono_glue (· > ·) (fun h1 h2 ↦ h2.trans h1) hx.1
              (fun r ↦ ⟨(hmid.1 r).2, (hmid.1 r).1⟩) (fun r₁ r₂ hr ↦ hmid.2 hr)⟩
            dsimp [θ]; split_ifs
            · exact ⟨hy.1.trans hx.1, hx.2⟩
            · exact ⟨hy.1, hx.1.trans hx.2⟩
            · exact ⟨hy.1.trans (hmid.1 _).1, (hmid.1 _).2.trans hx.2⟩
        obtain ⟨θ₀, hθ₀⟩ := orderedSimplex_nonempty (m + 2) hab
        have hK0_pos : 0 < simplexKernelProd g (m + 2) a b θ₀ := by
          rw [simplexKernelProd_def]
          exact Finset.prod_pos fun _ _ ↦ hg_pos _ _
        refine ⟨H θ₀, div_pos (hM.apply_pos_of_mem_orderedSimplex (by omega)
          (lt_trans hz₁ ha.1) (lt_trans hz₁ hb.1) hab hθ₀) hK0_pos, fun θ hθ ↦ ?_⟩
        have hx₀ := (mem_orderedSimplex.mp hθ₀).1 j0
        have hx := (mem_orderedSimplex.mp hθ).1 j0
        obtain ⟨y, hy, hx_ay, hx₀_ay⟩ := exists_common_right_uIoo hx hx₀
        obtain ⟨φ, hφ, hφ0, hφl⟩ := hbridge hy hx_ay
        obtain ⟨φ₀, hφ₀, hφ₀0, hφ₀l⟩ := hbridge hy hx₀_ay
        obtain ⟨Lx, hLx⟩ := hL_dep hx
        obtain ⟨Lx₀, hLx₀⟩ := hL_dep hx₀
        obtain ⟨Ry, hRy⟩ := hR_dep hy
        have hH_eq : H θ = H θ₀ :=
          ((hLx hθ rfl).trans (hLx hφ hφ0).symm).trans
            (((hRy hφ hφl).trans (hRy hφ₀ hφ₀l).symm).trans
              ((hLx₀ hφ₀ hφ₀0).trans (hLx₀ hθ₀ rfl).symm))
        have hKne : simplexKernelProd g (m + 2) a b θ ≠ 0 := by
          rw [simplexKernelProd_def]
          exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (hg_pos _ _).ne'
        rw [← hH_eq]; dsimp only [H]; exact (div_mul_cancel₀ _ hKne).symm
  refine ⟨g, hg_meas, hg_sym, hg_pos, fun n hn {a b} ha hb hab ↦ ?_, fun {a b} ha hb hab x ↦ ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ := hprod_ind n hn ha hb hab
    have hintΛ : IntegrableOn (fun θ ↦ C⁻¹ * Λ n a b θ) (orderedSimplex n a b) volume :=
      (hΛ.integrable (lt_trans hz₁ ha.1) (lt_trans hz₁ hb.1) hab).integrableOn.const_mul C⁻¹
    exact hintΛ.congr_fun (fun θ hθ ↦ by dsimp only; rw [hC θ hθ, inv_mul_cancel_left₀ hC_pos.ne'])
      (measurableSet_orderedSimplex n a b)
  · rw [h1_form ha hb hab x, hnorm ha hb hab]

private noncomputable def exhaustLo (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
private def exhaustHi (k : ℕ) : ℝ := (k : ℝ) + 2

private lemma exhaustLo_pos (k : ℕ) : 0 < exhaustLo k := by
  dsimp only [exhaustLo]; positivity

private lemma exhaustLo_lt_hi (k : ℕ) : exhaustLo k < exhaustHi k := by
  dsimp only [exhaustLo, exhaustHi]
  have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (1 / ((k : ℝ) + 2)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma exhaustIoo_mono {k m : ℕ} (hkm : k ≤ m) :
    Set.Ioo (exhaustLo k) (exhaustHi k) ⊆ Set.Ioo (exhaustLo m) (exhaustHi m) := by
  dsimp only [exhaustLo, exhaustHi]
  exact Set.Ioo_subset_Ioo
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 2))
    (by exact_mod_cast Nat.add_le_add_right hkm 2)

private lemma measurable_nat_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
  intro s _
  have heq : (Nat.ceil : ℝ → ℕ) ⁻¹' s = ⋃ k ∈ s, (Nat.ceil : ℝ → ℕ) ⁻¹' {k} := by
    ext x; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  rcases k with _ | k
  · have h0 : (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Set.Iic 0 := by ext x; simp
    rw [h0]; exact measurableSet_Iic
  · have hsucc : (Nat.ceil : ℝ → ℕ) ⁻¹' {k + 1} = Set.Ioc (k : ℝ) (k + 1 : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro hk
        exact ⟨Nat.lt_ceil.mp (by rw [hk]; exact Nat.lt_succ_self k),
          by simpa only [Nat.cast_add, Nat.cast_one] using Nat.ceil_le.mp hk.le⟩
      · rintro ⟨hlt, hle⟩
        have h1 : k < Nat.ceil x := Nat.lt_ceil.mpr hlt
        have h2 : Nat.ceil x ≤ k + 1 := Nat.ceil_le.mpr (by exact_mod_cast hle)
        omega
    rw [hsucc]; exact measurableSet_Ioc

private lemma measurable_nat_index {α : Type*} [MeasurableSpace α] (idx : α → ℕ)
    (hidx : Measurable idx) (f : ℕ → α → ℝ) (hf : ∀ k, Measurable (f k)) :
    Measurable (fun a ↦ f (idx a) a) := by
  intro s hs
  have heq : (fun a ↦ f (idx a) a) ⁻¹' s = ⋃ k : ℕ, (idx ⁻¹' {k}) ∩ (f k ⁻¹' s) := by
    ext a; simp [Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hidx (measurableSet_singleton k)).inter ((hf k) hs)

/-- **Theorem 4.5 (Repaired characterization of symmetric two-sided Markov single-site
densities)**: a one-site probability density `Λ₁` extends to a symmetric two-sided spatial Markov
family `{Λ n}_{n ≥ 0}` if and only if on every bounded positive subinterval `(z₁, z₂) ⊂ (0, ∞)`
there exists a single jointly measurable, symmetric, strictly positive generating kernel `g` with
finite `n`-simplex integrals for all `n ≥ 1` and distinct `a, b ∈ (z₁, z₂)` such that
`Λ₁ a b x = (∫ t in Set.uIoo a b, g b t * g t a)⁻¹ * g b x * g x a` on `Set.uIoo a b`. -/
theorem exists_isTwoSidedMarkov_and_symmetric_iff {Λ₁ : ℝ → ℝ → ℝ → ℝ}
    (_h1 : IsOneSiteDensity Λ₁) :
    (∃ Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
        IsTwoSidedMarkov Λ ∧ IsSymmetricFamily Λ ∧
          ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x, Λ 1 a b (fun _ ↦ x) = Λ₁ a b x) ↔
      ∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ < z₂ →
        ∃ g : ℝ → ℝ → ℝ,
          Measurable (Function.uncurry g) ∧
          (∀ u v, g u v = g v u) ∧
          (∀ u v, 0 < g u v) ∧
          (∀ n, 1 ≤ n → ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
            IntegrableOn (simplexKernelProd g n a b) (orderedSimplex n a b) volume) ∧
          ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b → ∀ x,
            Λ₁ a b x = (Set.uIoo a b).indicator
              (fun y ↦ (∫ t in Set.uIoo a b, g b t * g t a)⁻¹ * g b y * g y a) x := by
  constructor
  · rintro ⟨Λ, hM, hSym, hΛ1⟩ z₁ z₂ hz₁ hz
    obtain ⟨g, hgm, hgs, hgp, hgi, hg1⟩ := one_to_generating_of_isTwoSidedMarkov hM hSym hz₁ hz
    exact ⟨g, hgm, hgs, hgp, hgi, fun {a b} ha hb hab x ↦
      (hΛ1 (lt_trans hz₁ ha.1) (lt_trans hz₁ hb.1) hab x).symm.trans (hg1 ha hb hab x)⟩
  · intro hgen
    have hex : ∃ g_seq : ℕ → ℝ → ℝ → ℝ,
        (∀ k, Measurable (Function.uncurry (g_seq k))) ∧
        (∀ k u v, g_seq k u v = g_seq k v u) ∧
        (∀ k u v, 0 < g_seq k u v) ∧
        (∀ k n, 1 ≤ n → ∀ {a b : ℝ}, a ∈ Set.Ioo (exhaustLo k) (exhaustHi k) →
          b ∈ Set.Ioo (exhaustLo k) (exhaustHi k) → a ≠ b →
          IntegrableOn (simplexKernelProd (g_seq k) n a b) (orderedSimplex n a b) volume) ∧
        (∀ k {a b : ℝ}, a ∈ Set.Ioo (exhaustLo k) (exhaustHi k) →
          b ∈ Set.Ioo (exhaustLo k) (exhaustHi k) → a ≠ b → ∀ x,
          Λ₁ a b x = (Set.uIoo a b).indicator (fun y ↦
            (∫ t in Set.uIoo a b, g_seq k b t * g_seq k t a)⁻¹ * g_seq k b y * g_seq k y a) x) :=
      ⟨fun k ↦ Classical.choose (hgen (exhaustLo_pos k) (exhaustLo_lt_hi k)),
        fun k ↦ (Classical.choose_spec (hgen (exhaustLo_pos k) (exhaustLo_lt_hi k))).1,
        fun k ↦ (Classical.choose_spec (hgen (exhaustLo_pos k) (exhaustLo_lt_hi k))).2.1,
        fun k ↦ (Classical.choose_spec (hgen (exhaustLo_pos k) (exhaustLo_lt_hi k))).2.2.1,
        fun k ↦ (Classical.choose_spec (hgen (exhaustLo_pos k) (exhaustLo_lt_hi k))).2.2.2.1,
        fun k ↦ (Classical.choose_spec (hgen (exhaustLo_pos k) (exhaustLo_lt_hi k))).2.2.2.2⟩
    obtain ⟨g_seq, hg_meas, hg_sym, hg_pos, hg_int, hg_one⟩ := hex
    let K₁ : ℝ → ℕ := fun x ↦ Nat.ceil (max (1 / x) x)
    let K : ℝ → ℝ → ℕ := fun a b ↦ max (K₁ a) (K₁ b)
    have hK₁_mem : ∀ {k : ℕ} {x : ℝ}, 0 < x → K₁ x ≤ k →
        x ∈ Set.Ioo (exhaustLo k) (exhaustHi k) := by
      intro k x hx hk
      have hceil : max (1 / x) x ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      refine ⟨?_, (le_max_right _ _).trans hceil |>.trans_lt (by dsimp [exhaustHi]; linarith)⟩
      have h1x : 1 / x < (k : ℝ) + 2 :=
        lt_of_le_of_lt ((le_max_left _ _).trans hceil) (by linarith)
      dsimp only [exhaustLo]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      rw [div_lt_iff₀ hx] at h1x; linarith
    have hK_mem : ∀ {a b : ℝ}, 0 < a → 0 < b →
        a ∈ Set.Ioo (exhaustLo (K a b)) (exhaustHi (K a b)) ∧
        b ∈ Set.Ioo (exhaustLo (K a b)) (exhaustHi (K a b)) := fun ha hb ↦
      ⟨hK₁_mem ha (le_max_left _ _), hK₁_mem hb (le_max_right _ _)⟩
    have hagree : ∀ {k₁ k₂ n : ℕ} {a b : ℝ},
        a ∈ Set.Ioo (exhaustLo k₁) (exhaustHi k₁) →
        b ∈ Set.Ioo (exhaustLo k₁) (exhaustHi k₁) →
        a ∈ Set.Ioo (exhaustLo k₂) (exhaustHi k₂) →
        b ∈ Set.Ioo (exhaustLo k₂) (exhaustHi k₂) →
        a ≠ b → ∀ θ : Fin n → ℝ,
          kernelFamilyOfG (g_seq k₁) n a b θ = kernelFamilyOfG (g_seq k₂) n a b θ := by
      intro k₁ k₂ n a b ha1 hb1 ha2 hb2 hab θ
      let m := min k₁ k₂
      have hm1 : m ≤ k₁ := min_le_left k₁ k₂
      have hm2 : m ≤ k₂ := min_le_right k₁ k₂
      have ham : a ∈ Set.Ioo (exhaustLo m) (exhaustHi m) := by
        rcases le_total k₁ k₂ with h | h
        · rw [show m = k₁ from min_eq_left h]; exact ha1
        · rw [show m = k₂ from min_eq_right h]; exact ha2
      have hbm : b ∈ Set.Ioo (exhaustLo m) (exhaustHi m) := by
        rcases le_total k₁ k₂ with h | h
        · rw [show m = k₁ from min_eq_left h]; exact hb1
        · rw [show m = k₂ from min_eq_right h]; exact hb2
      have h1_part : ∀ (k : ℕ) {u v : ℝ},
          u ∈ Set.Ioo (exhaustLo m) (exhaustHi m) →
          v ∈ Set.Ioo (exhaustLo m) (exhaustHi m) → u ≠ v →
          m ≤ k → (simplexPartition (g_seq k) 1 u v)⁻¹ =
            (∫ t in Set.uIoo u v, g_seq k v t * g_seq k t u)⁻¹ := by
        intro k u v hu hv huv hmk
        rw [← recFactorF_one (g_seq k) u v]
        exact (recFactorF_eq_inv_simplexPartition_on_Ioo
          (S := Set.Ioo (exhaustLo k) (exhaustHi k))
          (fun {_ _} _ _ ↦ hg_sym k _ _) Set.Subset.rfl (hg_int k) 1
          (exhaustIoo_mono hmk hu) (exhaustIoo_mono hmk hv) huv).symm
      refine kernelFamilyOfG_eq_of_eq_one_on_Ioo (exhaustLo_lt_hi m)
        (fun _ _ ↦ hg_sym k₁ _ _) (fun _ _ ↦ hg_sym k₂ _ _)
        (fun _ _ ↦ hg_pos k₁ _ _) (fun _ _ ↦ hg_pos k₂ _ _)
        (fun l hl {a' b'} ha' hb' ↦
          hg_int k₁ l hl (exhaustIoo_mono hm1 ha') (exhaustIoo_mono hm1 hb'))
        (fun l hl {a' b'} ha' hb' ↦
          hg_int k₂ l hl (exhaustIoo_mono hm2 ha') (exhaustIoo_mono hm2 hb'))
        (fun {u v} hu hv huv x hx ↦ ?_) n ham hbm hab θ
      have hu1 := exhaustIoo_mono hm1 hu
      have hv1 := exhaustIoo_mono hm1 hv
      have hu2 := exhaustIoo_mono hm2 hu
      have hv2 := exhaustIoo_mono hm2 hv
      have h_eq := (hg_one k₁ hu1 hv1 huv x).symm.trans (hg_one k₂ hu2 hv2 huv x)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← h1_part k₁ hu hv huv hm1, ← h1_part k₂ hu hv huv hm2] at h_eq
      exact h_eq
    let Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ := fun n a b θ ↦
      if n = 0 then 1 else if 0 < a ∧ 0 < b then kernelFamilyOfG (g_seq (K a b)) n a b θ else 0
    have hΛ_zero : ∀ a b θ, Λ 0 a b θ = 1 := fun a b θ ↦ by simp [Λ]
    have hΛ_eq : ∀ {k n : ℕ} {a b : ℝ},
        a ∈ Set.Ioo (exhaustLo k) (exhaustHi k) →
        b ∈ Set.Ioo (exhaustLo k) (exhaustHi k) → a ≠ b →
        ∀ θ : Fin n → ℝ, Λ n a b θ = kernelFamilyOfG (g_seq k) n a b θ := by
      intro k n a b ha hb hab θ
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hΛ_zero]
      · have ha0 : 0 < a := lt_trans (exhaustLo_pos k) ha.1
        have hb0 : 0 < b := lt_trans (exhaustLo_pos k) hb.1
        simp only [Λ, hn.ne', ↓reduceIte, ha0, hb0, and_self]
        exact hagree (hK_mem ha0 hb0).1 (hK_mem ha0 hb0).2 ha hb hab θ
    have hΛ_meas : ∀ n, Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ Λ n p.1 p.2.1 p.2.2) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Λ, ↓reduceIte]; exact measurable_const
      · simp only [Λ, hn.ne', ↓reduceIte]
        have hK_meas : Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ K p.1 p.2.1) := by
          have hK₁_meas : Measurable K₁ := measurable_nat_ceil.comp
            ((measurable_const.div measurable_id).max measurable_id)
          exact (hK₁_meas.comp measurable_fst).max (hK₁_meas.comp measurable_snd.fst)
        refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd.fst)) ?_ measurable_const
        exact measurable_nat_index (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ K p.1 p.2.1) hK_meas
          (fun k (p : ℝ × ℝ × (Fin n → ℝ)) ↦ kernelFamilyOfG (g_seq k) n p.1 p.2.1 p.2.2)
          (fun k ↦ measurable_kernelFamilyOfG (hg_meas k) n)
    refine ⟨Λ, isTwoSidedMarkov_iff.mpr ⟨isSiteDensityFamily_iff.mpr ⟨hΛ_zero, hΛ_meas, ?_⟩,
      hasTwoSidedMarkovEq_iff.mpr ?_, ?_⟩, isSymmetricFamily_iff.mpr ?_, ?_⟩
    · intro n hn a b ha hb hab
      obtain ⟨haI, hbI⟩ := hK_mem ha hb
      have hcongr : Λ n a b = kernelFamilyOfG (g_seq (K a b)) n a b :=
        funext (hΛ_eq haI hbI hab)
      rw [hcongr]
      have hd := kernelFamilyOfG_density_on_Ioo (fun {_ _} _ _ ↦ hg_pos (K a b) _ _)
        Set.Subset.rfl (hg_int (K a b)) hn haI hbI hab
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
    · intro n j a b ha hb hab θ hθ
      let k := K a b
      obtain ⟨haI, hbI⟩ := hK_mem ha hb
      have hxjI : θ j ∈ Set.Ioo (exhaustLo k) (exhaustHi k) :=
        Set.Ioo_subset_Ioo (le_inf haI.1.le hbI.1.le) (sup_le haI.2.le hbI.2.le) (hθ j)
      have hcongr_n : Λ n a b = kernelFamilyOfG (g_seq k) n a b :=
        funext (hΛ_eq haI hbI hab)
      have hmarg_eq : siteMarginal Λ n j a b (θ j) =
          siteMarginal (kernelFamilyOfG (g_seq k)) n j a b (θ j) := by
        simp only [siteMarginal_def, hcongr_n]
      have hpre_eq : Λ j.val a (θ j) (prefixTuple j θ) =
          kernelFamilyOfG (g_seq k) j.val a (θ j) (prefixTuple j θ) :=
        hΛ_eq haI hxjI (ne_left_of_mem_uIoo'' (hθ j)) _
      have hsuf_eq : Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) =
          kernelFamilyOfG (g_seq k) (n - 1 - j.val) (θ j) b (suffixTuple j θ) :=
        hΛ_eq hxjI hbI (ne_right_of_mem_uIoo'' (hθ j)) _
      rw [hΛ_eq haI hbI hab θ, hmarg_eq, hpre_eq, hsuf_eq]
      exact kernelFamilyOfG_markov_eq_on_Ioo (fun {_ _} _ _ ↦ hg_pos k _ _) Set.Subset.rfl
        (hg_int k) j haI hbI hab hθ
    · intro a b ha hb hab
      obtain ⟨haI, hbI⟩ := hK_mem ha hb
      have hcongr : (fun x ↦ Λ 1 a b (fun _ ↦ x)) =
          fun x ↦ kernelFamilyOfG (g_seq (K a b)) 1 a b (fun _ ↦ x) :=
        funext fun x ↦ hΛ_eq haI hbI hab _
      rw [hcongr]
      exact (kernelFamilyOfG_density_on_Ioo (fun {_ _} _ _ ↦ hg_pos (K a b) _ _)
        Set.Subset.rfl (hg_int (K a b)) le_rfl haI hbI hab).2.2.2.2 rfl
    · intro n hn a b ha hb hab θ _
      let k := K a b
      obtain ⟨haI, hbI⟩ := hK_mem ha hb
      rw [hΛ_eq haI hbI hab θ, hΛ_eq hbI haI hab.symm (θ ∘ Fin.rev)]
      by_cases hθ : θ ∈ orderedSimplex n a b
      · have hθ' : θ ∘ Fin.rev ∈ orderedSimplex n b a := orderedSimplex_comm_rev.mpr hθ
        rw [kernelFamilyOfG_of_mem _ hn hθ, kernelFamilyOfG_of_mem _ hn hθ',
          simplexPartition_symm_on_Ioo (fun {_ _} _ _ ↦ hg_sym k _ _) Set.Subset.rfl n haI hbI,
          simplexKernelProd_symm_on (S := Set.Ioo (exhaustLo k) (exhaustHi k))
            (fun {_ _} _ _ ↦ hg_sym k _ _) (fun i ↦ boundaryCoord_mem_Ioo_of_mem haI hbI hθ i)]
      · rw [kernelFamilyOfG_of_notMem _ hn hθ,
          kernelFamilyOfG_of_notMem _ hn (fun h ↦ hθ (orderedSimplex_comm_rev.mp h))]
    · intro a b ha hb hab x
      let k := K a b
      obtain ⟨haI, hbI⟩ := hK_mem ha hb
      rw [hΛ_eq haI hbI hab (fun _ ↦ x), hg_one k haI hbI hab x]
      by_cases hx : x ∈ Set.uIoo a b
      · have hmem : (fun _ : Fin 1 ↦ x) ∈ orderedSimplex 1 a b := by
          rw [mem_orderedSimplex]; exact ⟨fun _ ↦ hx, (lt_or_gt_of_ne hab).imp
            (fun h ↦ ⟨h, fun i j hij ↦ absurd (Fin.ext (by omega) : i = j) hij.ne⟩)
            (fun h ↦ ⟨h, fun i j hij ↦ absurd (Fin.ext (by omega) : i = j) hij.ne⟩)⟩
        rw [kernelFamilyOfG_of_mem (g_seq k) le_rfl hmem, Set.indicator_of_mem hx,
          simplexKernelProd_one, ← recFactorF_eq_inv_simplexPartition_on_Ioo
            (S := Set.Ioo (exhaustLo k) (exhaustHi k))
            (fun _ _ ↦ hg_sym k _ _) Set.Subset.rfl (hg_int k) 1 haI hbI hab,
          recFactorF_one, hg_sym k a x, hg_sym k x b]; ring
      · have hnot : (fun _ : Fin 1 ↦ x) ∉ orderedSimplex 1 a b := fun h ↦
          hx ((mem_orderedSimplex.mp h).1 0)
        rw [kernelFamilyOfG_of_notMem (g_seq k) le_rfl hnot, Set.indicator_of_notMem hx]

end Papers.arxiv_2411_11425

end
