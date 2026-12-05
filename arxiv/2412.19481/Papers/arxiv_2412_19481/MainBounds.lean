module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmeng Liu, Changjiang Bu, "A tensor's
   spectral bound on the clique number", arXiv:2412.19481v1 (arXiv:2412.19481),
   https://arxiv.org/abs/2412.19481v1, DOI: https://doi.org/10.1016/j.disc.2025.114694. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_19481.Preliminaries

import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

/-!
# Main Clique-Tensor Spectral Bound and Complete Regular Multipartite Equality

Section 1 and Section 3 main clique-number spectral bounds for Chunmeng Liu and Changjiang Bu,
*A tensor's spectral bound on the clique number* (`arXiv:2412.19481v1`,
`1.tex`), establishing the coordinate partial-derivative shift
identity, the high-order Motzkin–Straus theorem, existence of a
unit nonnegative principal eigenvector, the Rayleigh–clique-polynomial identity,
the `t`-clique tensor spectral bound and its complete regular `ω`-partite equality
characterization, and an intended-domain sharpness witness on `K_{2,2,2}` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2412_19481.cliquePolyDeriv`, `Papers.arxiv_2412_19481.zykovShift`,
  `Papers.arxiv_2412_19481.cliquePoly_zykovShift_sub`
- `Papers.arxiv_2412_19481.cliqueLagrangian_attained_eq_choose_mul_rpow`
- `Papers.arxiv_2412_19481.exists_unit_nonneg_eigenvector_cliqueSpectralRadius`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_eq_mul_cliquePoly_of_isEigenvector`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_le_cliqueNum_bound`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_completeEquipartiteGraph_eq_cliqueNum_bound`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_eq_cliqueNum_bound_of_completeMultipartiteFin`
- `cliqueSpectralRadius_eq_cliqueNum_bound_of_isRegular_isCompleteMultipartite` (in namespace
  `Papers.arxiv_2412_19481`)
- `Papers.arxiv_2412_19481.thm_main_completeEquipartite_3_2_witness`

## Source correspondence

Corresponds to `1.tex` (`arXiv:2412.19481v1`):
- Section 3 (`\label{equ2}`, `lines 292–312`):
  `cliquePolyDeriv`, `zykovShift`, `cliquePoly_zykovShift_sub`
- Section 3 (`\label{lem1}`, `lines 269–329`):
  `cliqueLagrangian_attained_eq_choose_mul_rpow`
- Section 3 (`line 335`):
  `exists_unit_nonneg_eigenvector_cliqueSpectralRadius`
- Section 3 (`\label{equ3}`, `line 338`):
  `cliqueSpectralRadius_eq_mul_cliquePoly_of_isEigenvector`
- Section 1 & Section 3 (`\label{thm main}` inequality, `lines 156–161`, `340–348`):
  `cliqueSpectralRadius_le_cliqueNum_bound`
- Section 1 & Section 3 (`\label{thm main}` equality, `lines 162`, `350–359`):
  `cliqueSpectralRadius_completeEquipartiteGraph_eq_cliqueNum_bound`,
  `cliqueSpectralRadius_eq_cliqueNum_bound_of_completeMultipartiteFin`,
  `cliqueSpectralRadius_eq_cliqueNum_bound_of_isRegular_isCompleteMultipartite`
- Intended-domain sharpness witness:
  `thm_main_completeEquipartite_3_2_witness`

## Formalization Notes

None on theorem statements. In the proof text of `\label{thm main}` (`1.tex`, lines 350–359), for a
complete regular `ω`-partite graph `G` on `n` vertices the authors write `|C_t(G)| = ω^t C(ω, t)`
and `ρ_t(G) = ω^(t-1) C(ω-1, t-1)`, conflating the part size `m = n / ω` with `ω`; the exact counts
are `|C_t(G)| = m^t C(ω, t)` and `ρ_t(G) = m^(t-1) C(ω-1, t-1)`, so the stated equality in
`\label{thm main}` (`1.tex:162`) holds for every `m ≥ 1` (witnessed at `m = 2 ≠ 3 = ω` by
`thm_main_completeEquipartite_3_2_witness`).
-/

public section

namespace Papers.arxiv_2412_19481

open SimpleGraph
open scoped Finset

/-! ### 1. Zykov Coordinate Shift and High-Order Motzkin–Straus Theorem -/

/-- Formal coordinate partial derivative `S_G(v, x) = ∑_{s ∈ C_t(G), v ∈ s} ∏_{w ∈ s \ {v}} x_w`
of the `t`-clique polynomial `G.cliquePoly t x` at vertex `v`. -/
def cliquePolyDeriv {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (v : V) (x : V → ℝ) : ℝ :=
  ∑ s ∈ (G.cliqueFinset t).filter (v ∈ ·), ∏ w ∈ s.erase v, x w

/-- Definitional unfolding of `cliquePolyDeriv`. -/
theorem cliquePolyDeriv_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (v : V) (x : V → ℝ) :
    cliquePolyDeriv G t v x =
      ∑ s ∈ (G.cliqueFinset t).filter (v ∈ ·), ∏ w ∈ s.erase v, x w := by rfl

/-- Coordinate mass transfer `y` shifting all weight from vertex `j` onto vertex `i`:
`y i = x i + x j` (when `i ≠ j`), `y j = 0`, and `y m = x m` for `m ∉ {i, j}`. -/
def zykovShift {V : Type*} [DecidableEq V] (x : V → ℝ) (i j : V) : V → ℝ :=
  Function.update (Function.update x i (x i + x j)) j 0

/-- Definitional unfolding of `zykovShift`. -/
theorem zykovShift_def {V : Type*} [DecidableEq V] (x : V → ℝ) (i j : V) :
    zykovShift x i j = Function.update (Function.update x i (x i + x j)) j 0 := by rfl

@[simp]
theorem zykovShift_apply_right {V : Type*} [DecidableEq V] (x : V → ℝ) (i j : V) :
    zykovShift x i j j = 0 := by
  simp [zykovShift_def]

theorem zykovShift_apply_left {V : Type*} [DecidableEq V] (x : V → ℝ) {i j : V} (hij : i ≠ j) :
    zykovShift x i j i = x i + x j := by
  simp [zykovShift_def, hij]

theorem zykovShift_apply_of_ne {V : Type*} [DecidableEq V] (x : V → ℝ) {i j m : V}
    (hmi : m ≠ i) (hmj : m ≠ j) :
    zykovShift x i j m = x m := by
  simp [zykovShift_def, hmi, hmj]

private lemma zykovShift_nonneg_and_sum {V : Type*} [Fintype V] [DecidableEq V] {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) {i j : V} (hij : i ≠ j) :
    (∀ v, 0 ≤ zykovShift x i j v) ∧ ∑ v, zykovShift x i j v = ∑ v, x v := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · by_cases hvj : v = j
    · subst hvj; simp
    · by_cases hvi : v = i
      · subst hvi; rw [zykovShift_apply_left x hij]; exact add_nonneg (hx0 _) (hx0 _)
      · rw [zykovShift_apply_of_ne x hvi hvj]; exact hx0 v
  · have hmem_j : j ∈ (Finset.univ : Finset V).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hmem_j,
      zykovShift_apply_left x hij, zykovShift_apply_right]
    have hrest : ∑ v ∈ ((Finset.univ : Finset V).erase i).erase j, zykovShift x i j v =
        ∑ v ∈ ((Finset.univ : Finset V).erase i).erase j, x v :=
      Finset.sum_congr rfl fun v hv ↦ by
        have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
        have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        exact zykovShift_apply_of_ne x hvi hvj
    rw [hrest]
    have hsum_x : ∑ v : V, x v =
        x i + (x j + ∑ v ∈ ((Finset.univ : Finset V).erase i).erase j, x v) := by
      rw [Finset.add_sum_erase _ _ hmem_j, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    linarith

/-- **Zykov coordinate-shift identity**: for distinct non-adjacent vertices `i, j` in `G`,
shifting weight from `j` to `i` changes `G.cliquePoly t` by
`x j * (cliquePolyDeriv G t i x - cliquePolyDeriv G t j x)`. -/
theorem cliquePoly_zykovShift_sub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (x : V → ℝ) {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    G.cliquePoly t (zykovShift x i j) - G.cliquePoly t x =
      x j * (cliquePolyDeriv G t i x - cliquePolyDeriv G t j x) := by
  let Pi := (G.cliqueFinset t).filter (i ∈ ·)
  let Pj := (G.cliqueFinset t).filter (j ∈ ·)
  let P0 := (G.cliqueFinset t).filter fun s ↦ i ∉ s ∧ j ∉ s
  have hdisj_ij : Disjoint Pi Pj := Finset.disjoint_left.mpr fun s hsi hsj ↦
    hnadj ((G.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hsi).1).isClique
      (Finset.mem_filter.mp hsi).2 (Finset.mem_filter.mp hsj).2 hij)
  have hdisj_i0 : Disjoint Pi P0 := Finset.disjoint_left.mpr fun _ hsi hs0 ↦
    (Finset.mem_filter.mp hs0).2.1 (Finset.mem_filter.mp hsi).2
  have hdisj_j0 : Disjoint Pj P0 := Finset.disjoint_left.mpr fun _ hsj hs0 ↦
    (Finset.mem_filter.mp hs0).2.2 (Finset.mem_filter.mp hsj).2
  have hunion : G.cliqueFinset t = (Pi ∪ Pj) ∪ P0 := by
    ext s
    simp only [Pi, Pj, P0, Finset.mem_union, Finset.mem_filter]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> tauto
  have hsplit : ∀ z : V → ℝ, G.cliquePoly t z =
      (∑ s ∈ Pi, ∏ w ∈ s, z w) + (∑ s ∈ Pj, ∏ w ∈ s, z w) + (∑ s ∈ P0, ∏ w ∈ s, z w) := by
    intro z
    rw [G.cliquePoly_def, hunion,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_i0, hdisj_j0⟩),
      Finset.sum_union hdisj_ij]
  have hPi_y : ∑ s ∈ Pi, ∏ w ∈ s, zykovShift x i j w =
      (x i + x j) * cliquePolyDeriv G t i x := by
    rw [cliquePolyDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsj : j ∉ s := fun hj ↦ (Finset.disjoint_left.mp hdisj_ij hs)
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hj⟩)
    rw [← Finset.mul_prod_erase s (zykovShift x i j) (Finset.mem_filter.mp hs).2,
      zykovShift_apply_left x hij]
    refine congrArg ((x i + x j) * ·) (Finset.prod_congr rfl fun w hw ↦ ?_)
    exact zykovShift_apply_of_ne x (Finset.mem_erase.mp hw).1
      (fun heq ↦ hsj (heq ▸ Finset.erase_subset i s hw))
  have hPj_y : ∑ s ∈ Pj, ∏ w ∈ s, zykovShift x i j w = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [← Finset.mul_prod_erase s (zykovShift x i j) (Finset.mem_filter.mp hs).2,
        zykovShift_apply_right, zero_mul]
  have hP0_y : ∑ s ∈ P0, ∏ w ∈ s, zykovShift x i j w = ∑ s ∈ P0, ∏ w ∈ s, x w :=
    Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun w hw ↦ by
      have h := (Finset.mem_filter.mp hs).2
      exact zykovShift_apply_of_ne x (fun heq ↦ h.1 (heq ▸ hw)) (fun heq ↦ h.2 (heq ▸ hw))
  have hPi_x : ∑ s ∈ Pi, ∏ w ∈ s, x w = x i * cliquePolyDeriv G t i x := by
    rw [cliquePolyDeriv_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦
      (Finset.mul_prod_erase s x (Finset.mem_filter.mp hs).2).symm
  have hPj_x : ∑ s ∈ Pj, ∏ w ∈ s, x w = x j * cliquePolyDeriv G t j x := by
    rw [cliquePolyDeriv_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦
      (Finset.mul_prod_erase s x (Finset.mem_filter.mp hs).2).symm
  rw [hsplit (zykovShift x i j), hsplit x, hPi_y, hPj_y, hP0_y, hPi_x, hPj_x]
  ring

private lemma choose_div_pow_mono {s ω t : ℕ} (hs : 1 ≤ s) (hsω : s ≤ ω) :
    (s.choose t : ℝ) / (s : ℝ) ^ t ≤ (ω.choose t : ℝ) / (ω : ℝ) ^ t := by
  by_cases hts : t ≤ s
  · have htω : t ≤ ω := hts.trans hsω
    have hrep : ∀ k : ℕ, 1 ≤ k → t ≤ k → (k.choose t : ℝ) / (k : ℝ) ^ t =
        (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
      intro k hk htk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hdesc : (k.descFactorial t : ℝ) = ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
        rw [Nat.descFactorial_eq_prod_range]
        push_cast
        exact Finset.prod_congr rfl fun i hi ↦ by
          rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
      have hmul : (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) * (k : ℝ) ^ t =
          ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
        rw [show (k : ℝ) ^ t = ∏ _i ∈ Finset.range t, (k : ℝ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hk_ne]
      have hch : (k.choose t : ℝ) * (t.factorial : ℝ) = (k.descFactorial t : ℝ) := by
        exact_mod_cast (mul_comm (k.choose t) t.factorial).trans
          (Nat.descFactorial_eq_factorial_mul_choose k t).symm
      calc (k.choose t : ℝ) / (k : ℝ) ^ t
          = ((k.choose t : ℝ) * (t.factorial : ℝ)) / ((t.factorial : ℝ) * (k : ℝ) ^ t) := by
              field_simp [hk_ne, hfac_ne]
        _ = ((∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) * (k : ℝ) ^ t) /
              ((t.factorial : ℝ) * (k : ℝ) ^ t) := by rw [hch, hdesc, hmul]
        _ = (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
              field_simp [hk_ne, hfac_ne]
    rw [hrep s hs hts, hrep ω (hs.trans hsω) htω]
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (by positivity)
    · intro i hi
      have his : (i : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le.trans hts
      linarith [div_le_one_of_le₀ his hs_pos.le]
    · intro i _; gcongr
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
    positivity

/-- **High-order Motzkin–Straus theorem**: for any nonempty finite simple graph `G` and
`t ≤ G.cliqueNum`, the `t`-clique Lagrangian equals `C(G.cliqueNum, t) * G.cliqueNum ^ (-t)` and
is attained by a nonnegative simplex vector, proved via minimal-support Zykov shifting and
Maclaurin's inequality. -/
theorem cliqueLagrangian_attained_eq_choose_mul_rpow {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : t ≤ G.cliqueNum) :
    G.cliqueLagrangian t = (G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ) ^ (-(t : ℝ)) ∧
      ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ G.cliquePoly t x = G.cliqueLagrangian t := by
  have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hω_pos : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.mpr hω1
  have hrpow_inv : (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t =
      (G.cliqueNum.choose t : ℝ) * (G.cliqueNum : ℝ) ^ (-(t : ℝ)) := by
    rw [Real.rpow_neg hω_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  let x₀ : V → ℝ := fun v ↦ if v ∈ K then 1 / (G.cliqueNum : ℝ) else 0
  have hx₀0 : ∀ v, 0 ≤ x₀ v := fun v ↦ by dsimp [x₀]; split_ifs <;> positivity
  have hx₀1 : ∑ v, x₀ v = 1 := by simp [x₀, hK.card_eq, hω_pos.ne']
  have hx₀_val : G.cliquePoly t x₀ = (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t := by
    rw [G.cliquePoly_eq_esymmSum_of_isClique hK.isClique t fun v hv ↦ by simp [x₀, hv],
      Finset.esymmSum_congr K t (y := fun _ ↦ 1 / (G.cliqueNum : ℝ)) fun v hv ↦ by simp [x₀, hv],
      Finset.esymmSum_const, hK.card_eq, one_div, inv_pow, div_eq_mul_inv]
  have hlower : (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t ≤ G.cliqueLagrangian t :=
    hx₀_val ▸ G.cliquePoly_le_cliqueLagrangian t hx₀0 hx₀1
  have hupper : G.cliqueLagrangian t ≤ (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t := by
    let P : ℕ → Prop := fun s ↦ ∃ x : V → ℝ,
      (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ G.cliquePoly t x = G.cliqueLagrangian t ∧
        (Finset.univ.filter fun v ↦ 0 < x v).card = s
    have hP : ∃ s, P s := by
      obtain ⟨x, hx0, hx1, hmax⟩ := G.exists_maximizer_cliquePoly t
      exact ⟨_, x, hx0, hx1, hmax, rfl⟩
    classical
    obtain ⟨x, hx0, hx1, hmax, hcard⟩ := Nat.find_spec hP
    have hmin : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → ∑ v, y v = 1 →
        G.cliquePoly t y = G.cliqueLagrangian t →
        (Finset.univ.filter fun v ↦ 0 < x v).card ≤ (Finset.univ.filter fun v ↦ 0 < y v).card :=
      fun y hy0 hy1 hymax ↦ hcard ▸ Nat.find_min' hP ⟨y, hy0, hy1, hymax, rfl⟩
    let S : Finset V := Finset.univ.filter fun v ↦ 0 < x v
    have hS_clique : G.IsClique (S : Set V) := by
      intro u hu v hv huv
      by_contra hnadj
      have hshift_contra : ∀ i j : V, i ∈ S → j ∈ S → i ≠ j → ¬ G.Adj i j →
          cliquePolyDeriv G t j x ≤ cliquePolyDeriv G t i x → False := by
        intro i j hi hj hij hnadj_ij hderiv_le
        have hi_pos : 0 < x i := (Finset.mem_filter.mp hi).2
        have hj_pos : 0 < x j := (Finset.mem_filter.mp hj).2
        obtain ⟨hy0, hy1⟩ := zykovShift_nonneg_and_sum hx0 hij
        rw [hx1] at hy1
        have hdiff := cliquePoly_zykovShift_sub G t x hij hnadj_ij
        have hdiff_nn : 0 ≤ G.cliquePoly t (zykovShift x i j) - G.cliquePoly t x := by
          rw [hdiff]
          exact mul_nonneg hj_pos.le (sub_nonneg.mpr hderiv_le)
        rcases lt_or_eq_of_le hdiff_nn with hgt | heq
        · linarith [G.cliquePoly_le_cliqueLagrangian t hy0 hy1, hmax]
        · have hy_max : G.cliquePoly t (zykovShift x i j) = G.cliqueLagrangian t := by
            linarith [hmax, heq]
          have hsupp_sub : (Finset.univ.filter fun w ↦ 0 < zykovShift x i j w) ⊆ S.erase j := by
            intro w hw
            have hw_pos : 0 < zykovShift x i j w := (Finset.mem_filter.mp hw).2
            have hwj : w ≠ j := fun h ↦ by subst h; simp at hw_pos
            refine Finset.mem_erase.mpr ⟨hwj, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
            by_cases hwi : w = i
            · subst hwi; exact hi_pos
            · rwa [zykovShift_apply_of_ne x hwi hwj] at hw_pos
          have hlt_card : (Finset.univ.filter fun w ↦ 0 < zykovShift x i j w).card < S.card :=
            (Finset.card_le_card hsupp_sub).trans_lt (Finset.card_erase_lt_of_mem hj)
          exact absurd (hmin _ hy0 hy1 hy_max) (not_le_of_gt hlt_card)
      rcases le_total (cliquePolyDeriv G t v x) (cliquePolyDeriv G t u x) with hle | hle
      · exact hshift_contra u v (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) huv hnadj hle
      · exact hshift_contra v u (Finset.mem_coe.mp hv) (Finset.mem_coe.mp hu) huv.symm
          (fun h ↦ hnadj h.symm) hle
    have hx_out : ∀ v ∉ S, x v = 0 := fun v hv ↦
      le_antisymm (le_of_not_gt fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩))
        (hx0 v)
    have hsumS : ∑ v ∈ S, x v = 1 :=
      hx1 ▸ Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hx_out v hv
    have hS_pos : 1 ≤ S.card := by
      by_contra h0; simp [Finset.card_eq_zero.mp (by omega : S.card = 0)] at hsumS
    have hS_le_ω : S.card ≤ G.cliqueNum := hS_clique.card_le_cliqueNum
    rw [← hmax, G.cliquePoly_eq_esymmSum_of_isClique hS_clique t hx_out]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · by_cases htS : t ≤ S.card
      · have hmac := maclaurin_ineq_avg S ht_pos htS fun v _ ↦ hx0 v
        rw [hsumS] at hmac
        have ht_rpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
        have hch_pos : (0 : ℝ) < S.card.choose t := Nat.cast_pos.mpr (Nat.choose_pos htS)
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg
          (div_nonneg (S.esymmSum_nonneg t fun v _ ↦ hx0 v) hch_pos.le) _) hmac t
        rw [← Real.rpow_natCast _ t,
          ← Real.rpow_mul (div_nonneg (S.esymmSum_nonneg t fun v _ ↦ hx0 v) hch_pos.le),
          one_div_mul_cancel ht_rpos.ne', Real.rpow_one, one_div, inv_pow,
          div_le_iff₀ hch_pos, ← div_eq_inv_mul] at hpow
        exact hpow.trans (choose_div_pow_mono hS_pos hS_le_ω)
      · rw [Finset.esymmSum_of_gt S (by omega)]; positivity
  have hlag_eq : G.cliqueLagrangian t = (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t :=
    le_antisymm hupper hlower
  exact ⟨hlag_eq.trans hrpow_inv, x₀, hx₀0, hx₀1, hx₀_val.trans hlag_eq.symm⟩

/-! ### 2. Principal Eigenvector, Clique-Number Spectral Bound, and Equipartite Equality -/

/-- **Existence of a unit nonnegative principal eigenvector**: for any nonempty finite simple
graph `G` and `2 ≤ t`, there exists a nonnegative vector `x` with `∑ v, x v ^ t = 1` that is an
eigenvector of `G.cliqueTensor t` for `G.cliqueSpectralRadius t`. -/
theorem exists_unit_nonneg_eigenvector_cliqueSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v ^ t = 1 ∧
      (G.cliqueTensor t).IsEigenvector (G.cliqueSpectralRadius t) x := by
  refine ⟨Hypermatrix.principalEigenvector ht (G.cliqueTensor t), ?_, ?_, ?_⟩
  · exact (Hypermatrix.principalEigenvector_mem_unitSphereNonneg ht (G.cliqueTensor t)).1
  · exact (Hypermatrix.principalEigenvector_mem_unitSphereNonneg ht (G.cliqueTensor t)).2
  · rw [G.cliqueSpectralRadius_def, Hypergraph.spectralRadius_def, ← G.cliqueTensor_def]
    exact Hypermatrix.isEigenvector_principalEigenvector ht
      (G.isSymmetric_cliqueTensor t) (G.isNonneg_cliqueTensor t)

/-- **Eigenvalue–clique-polynomial identity**: if `1 ≤ t` and `x` is an eigenvector of
`G.cliqueTensor t` for `G.cliqueSpectralRadius t` normalized by `∑ v, x v ^ t = 1`, then
`G.cliqueSpectralRadius t = t * G.cliquePoly t x`. -/
theorem cliqueSpectralRadius_eq_mul_cliquePoly_of_isEigenvector {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {x : V → ℝ}
    (hx_sum : ∑ v, x v ^ t = 1)
    (hx_eig : (G.cliqueTensor t).IsEigenvector (G.cliqueSpectralRadius t) x) :
    G.cliqueSpectralRadius t = (t : ℝ) * G.cliquePoly t x := by
  rw [← G.eval_cliqueTensor ht x, hx_eig.eval_eq ht, hx_sum, mul_one]

/-- **Clique-number spectral bound**: for any nonempty finite simple graph `G` and `1 ≤ t`,
`G.cliqueSpectralRadius t ≤ (t / ω(G)) * C(ω(G), t)^(1/t) * #(G.cliqueFinset t)^((t-1)/t)`. -/
theorem cliqueSpectralRadius_le_cliqueNum_bound {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    G.cliqueSpectralRadius t ≤
      ((t : ℝ) / (G.cliqueNum : ℝ)) * ((G.cliqueNum.choose t : ℝ) ^ (1 / (t : ℝ))) *
        (#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hω_ne : (G.cliqueNum : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr G.cliqueNum_ne_zero_of_finite
    simp [G.cliqueSpectralRadius_one, hω_ne]
  · by_cases htw : t ≤ G.cliqueNum
    · set ω : ℕ := G.cliqueNum
      have hω_pos : (0 : ℝ) < ω :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have ht_gt1 : (1 : ℝ) < t := by exact_mod_cast ht2
      obtain ⟨x, hx0, hx1, hx_eig⟩ := exists_unit_nonneg_eigenvector_cliqueSpectralRadius G ht2
      have hrho := cliqueSpectralRadius_eq_mul_cliquePoly_of_isEigenvector G ht hx1 hx_eig
      let y : V → ℝ := fun v ↦ x v ^ t
      have hy0 : ∀ v : V, 0 ≤ y v := fun v ↦ pow_nonneg (hx0 v) t
      have hy1 : ∑ v : V, y v = 1 := hx1
      have hprod_eq : ∀ s ∈ G.cliqueFinset t,
          ∏ v ∈ s, x v = (1 : ℝ) * (∏ v ∈ s, y v) ^ (1 / (t : ℝ)) := fun s _ ↦ by
        rw [one_mul, show ∏ v ∈ s, y v = (∏ v ∈ s, x v) ^ t by simp [y, Finset.prod_pow],
          ← Real.rpow_natCast (∏ v ∈ s, x v) t,
          ← Real.rpow_mul (Finset.prod_nonneg fun v _ ↦ hx0 v),
          mul_one_div_cancel ht_pos.ne', Real.rpow_one]
      have hpq : ((t : ℝ) / ((t : ℝ) - 1)).HolderConjugate (t : ℝ) :=
        (Real.HolderConjugate.conjExponent ht_gt1).symm
      have hholder : G.cliquePoly t x ≤
          (#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
            (G.cliquePoly t y) ^ (1 / (t : ℝ)) := by
        rw [G.cliquePoly_def]
        calc ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v
            = ∑ s ∈ G.cliqueFinset t, (1 : ℝ) * (∏ v ∈ s, y v) ^ (1 / (t : ℝ)) :=
              Finset.sum_congr rfl hprod_eq
          _ ≤ (∑ _s ∈ G.cliqueFinset t, (1 : ℝ) ^ ((t : ℝ) / ((t : ℝ) - 1))) ^
                (1 / ((t : ℝ) / ((t : ℝ) - 1))) *
                (∑ s ∈ G.cliqueFinset t,
                  ((∏ v ∈ s, y v) ^ (1 / (t : ℝ))) ^ (t : ℝ)) ^ (1 / (t : ℝ)) :=
              (holder_ineq_and_eq_iff (G.cliqueFinset t) hpq (fun _ _ ↦ zero_le_one)
                fun s _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun v _ ↦ hy0 v) _).1
          _ = (#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
                (G.cliquePoly t y) ^ (1 / (t : ℝ)) := by
              have he1 : (∑ _s ∈ G.cliqueFinset t, (1 : ℝ) ^ ((t : ℝ) / ((t : ℝ) - 1))) =
                  (#(G.cliqueFinset t) : ℝ) := by simp [Real.one_rpow]
              have he2 : ∀ s ∈ G.cliqueFinset t,
                  ((∏ v ∈ s, y v) ^ (1 / (t : ℝ))) ^ (t : ℝ) = ∏ v ∈ s, y v := fun s _ ↦ by
                rw [← Real.rpow_mul (Finset.prod_nonneg fun v _ ↦ hy0 v),
                  one_div_mul_cancel ht_pos.ne', Real.rpow_one]
              rw [he1, one_div_div, Finset.sum_congr rfl he2, G.cliquePoly_def]
      have hlag_eq := (cliqueLagrangian_attained_eq_choose_mul_rpow G htw).1
      have hpoly_le : G.cliquePoly t y ≤ (ω.choose t : ℝ) * (ω : ℝ) ^ (-(t : ℝ)) :=
        (G.cliquePoly_le_cliqueLagrangian t hy0 hy1).trans_eq hlag_eq
      have hrpow_y : (G.cliquePoly t y) ^ (1 / (t : ℝ)) ≤
          ((ω.choose t : ℝ) ^ (1 / (t : ℝ))) / (ω : ℝ) := by
        have h1 := Real.rpow_le_rpow (G.cliquePoly_nonneg t hy0) hpoly_le
          (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hω_pos.le _),
          ← Real.rpow_mul hω_pos.le,
          show -(t : ℝ) * (1 / (t : ℝ)) = -1 by field_simp [ht_pos.ne'],
          Real.rpow_neg_one, ← div_eq_mul_inv] at h1
        exact h1
      rw [hrho]
      calc (t : ℝ) * G.cliquePoly t x
          ≤ (t : ℝ) * ((#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
              (G.cliquePoly t y) ^ (1 / (t : ℝ))) := mul_le_mul_of_nonneg_left hholder ht_pos.le
        _ ≤ (t : ℝ) * ((#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
              (((ω.choose t : ℝ) ^ (1 / (t : ℝ))) / (ω : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_y ?_) ht_pos.le
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ = ((t : ℝ) / (ω : ℝ)) * ((ω.choose t : ℝ) ^ (1 / (t : ℝ))) *
              (#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by ring
    · have hcf : G.CliqueFree t := fun s hs ↦ htw (hs.card_eq ▸ hs.isClique.card_le_cliqueNum)
      rw [G.cliqueSpectralRadius_of_cliqueFree hcf]
      positivity

/-- Exact equality with the clique-number spectral upper bound on `completeEquipartiteGraph ω m`
(`1 ≤ ω`, `1 ≤ m`, `1 ≤ t`). -/
theorem cliqueSpectralRadius_completeEquipartiteGraph_eq_cliqueNum_bound {ω m t : ℕ} (hω : 1 ≤ ω)
    (hm : 1 ≤ m) (ht : 1 ≤ t) :
    (completeEquipartiteGraph ω m).cliqueSpectralRadius t =
      ((t : ℝ) / ((completeEquipartiteGraph ω m).cliqueNum : ℝ)) *
        ((((completeEquipartiteGraph ω m).cliqueNum).choose t : ℝ) ^ (1 / (t : ℝ))) *
        (#((completeEquipartiteGraph ω m).cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
  rw [cliqueSpectralRadius_completeEquipartiteGraph hω hm ht,
    cliqueNum_completeEquipartiteGraph ω hm, card_cliqueFinset_completeEquipartiteGraph]
  obtain ⟨ω', rfl⟩ := Nat.exists_eq_add_of_le' hω
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hω_ne : ((ω' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht_pos : (0 : ℝ) < t' + 1 := by positivity
  have ht_ne : ((t' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hch : (((ω' + 1 : ℕ) : ℝ)) * ((ω'.choose t' : ℝ)) =
      (((ω' + 1).choose (t' + 1) : ℝ)) * ((t' + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq ω' t'
  have hrpow_m : ((m : ℝ) ^ (t' + 1)) ^ ((((t' + 1 : ℕ) : ℝ) - 1) / ((t' + 1 : ℕ) : ℝ)) =
      (m : ℝ) ^ t' := by
    rw [← Real.rpow_natCast (m : ℝ) (t' + 1), ← Real.rpow_mul hm_pos.le,
      show ((t' + 1 : ℕ) : ℝ) * ((((t' + 1 : ℕ) : ℝ) - 1) / ((t' + 1 : ℕ) : ℝ)) = (t' : ℝ) by
        field_simp [ht_pos.ne']; push_cast; ring, Real.rpow_natCast]
  have hc_eq : ((ω' + 1).choose (t' + 1) : ℝ) ^ (1 / ((t' + 1 : ℕ) : ℝ)) *
      ((ω' + 1).choose (t' + 1) : ℝ) ^ ((((t' + 1 : ℕ) : ℝ) - 1) / ((t' + 1 : ℕ) : ℝ)) =
      ((ω' + 1).choose (t' + 1) : ℝ) := by
    by_cases hc0 : (ω' + 1).choose (t' + 1) = 0
    · rw [hc0, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero ht_ne), zero_mul]
    · have hc_pos : (0 : ℝ) < (ω' + 1).choose (t' + 1) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      rw [← Real.rpow_add hc_pos,
        show 1 / ((t' + 1 : ℕ) : ℝ) + (((t' + 1 : ℕ) : ℝ) - 1) / ((t' + 1 : ℕ) : ℝ) = 1 by
          field_simp [ht_pos.ne']; ring,
        Real.rpow_one]
  rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hm_pos.le _),
    hrpow_m]
  calc ((ω'.choose t' : ℝ) * (m : ℝ) ^ t')
      = (((t' + 1 : ℕ) : ℝ) / ((ω' + 1 : ℕ) : ℝ)) * ((ω' + 1).choose (t' + 1) : ℝ) *
          (m : ℝ) ^ t' := by
        have hlin : (((t' + 1 : ℕ) : ℝ) / ((ω' + 1 : ℕ) : ℝ)) * ((ω' + 1).choose (t' + 1) : ℝ) =
            (ω'.choose t' : ℝ) := by
          rw [div_mul_eq_mul_div, mul_comm ((t' + 1 : ℕ) : ℝ), ← hch]
          field_simp [hω_ne]
        rw [hlin]
    _ = (((t' + 1 : ℕ) : ℝ) / ((ω' + 1 : ℕ) : ℝ)) *
          (((ω' + 1).choose (t' + 1) : ℝ) ^ (1 / ((t' + 1 : ℕ) : ℝ)) *
            ((ω' + 1).choose (t' + 1) : ℝ) ^ ((((t' + 1 : ℕ) : ℝ) - 1) / ((t' + 1 : ℕ) : ℝ))) *
          (m : ℝ) ^ t' := by rw [hc_eq]
    _ = (((t' + 1 : ℕ) : ℝ) / ((ω' + 1 : ℕ) : ℝ)) *
          ((ω' + 1).choose (t' + 1) : ℝ) ^ (1 / ((t' + 1 : ℕ) : ℝ)) *
          (((ω' + 1).choose (t' + 1) : ℝ) ^ ((((t' + 1 : ℕ) : ℝ) - 1) / ((t' + 1 : ℕ) : ℝ)) *
            (m : ℝ) ^ t') := by ring

private lemma cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hcf : G.CliqueFree (r + 1)) : G.cliqueNum ≤ r := by
  by_contra! hgt
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨S, hSK, hScard⟩ :=
    Finset.exists_subset_card_eq (by rw [hK.card_eq]; omega : r + 1 ≤ K.card)
  exact hcf S ⟨hK.isClique.subset (Finset.coe_subset.mpr hSK), hScard⟩

private lemma cliqueNum_eq_of_iso_completeEquipartite {V : Type*} {G : SimpleGraph V} {ω m : ℕ}
    (hm : 1 ≤ m) (e : G ≃g completeEquipartiteGraph ω m) : G.cliqueNum = ω := by
  classical
  have : Fintype V := Fintype.ofEquiv _ e.toEquiv.symm
  have hpoly : ∀ k : ℕ, (G.cliqueFinset k).card =
      ((completeEquipartiteGraph ω m).cliqueFinset k).card := fun k ↦ by
    have hp := e.cliquePoly_eq k (fun _ ↦ (1 : ℝ))
    simp only [SimpleGraph.cliquePoly_def, Function.comp_def, Finset.prod_const_one,
      Finset.sum_const, nsmul_eq_mul, mul_one] at hp
    exact_mod_cast hp
  refine le_antisymm ?_ ?_
  · refine cliqueNum_le_of_cliqueFree fun s hs ↦ ?_
    have hpos : 0 < (G.cliqueFinset (ω + 1)).card :=
      Finset.card_pos.mpr ⟨s, G.mem_cliqueFinset_iff.mpr hs⟩
    rw [hpoly (ω + 1), card_cliqueFinset_completeEquipartiteGraph, Nat.choose_succ_self,
      zero_mul] at hpos
    exact Nat.lt_irrefl 0 hpos
  · have hne : (G.cliqueFinset ω).Nonempty := by
      rw [← Finset.card_pos, hpoly ω, card_cliqueFinset_completeEquipartiteGraph,
        Nat.choose_self, one_mul]
      exact pow_pos hm ω
    obtain ⟨K, hK⟩ := hne
    exact (G.mem_cliqueFinset_iff.mp hK).card_eq ▸
      (G.mem_cliqueFinset_iff.mp hK).isClique.card_le_cliqueNum

/-- **Equality in the clique-number spectral bound (`Fin`-partition form)**: every regular graph
isomorphic to `completeMultipartiteGraphFin p` with nonempty parts `1 ≤ p i` and `2 ≤ t ≤ ω`
attains equality in `cliqueSpectralRadius_le_cliqueNum_bound`. -/
theorem cliqueSpectralRadius_eq_cliqueNum_bound_of_completeMultipartiteFin {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {ω t : ℕ} (p : Fin ω → ℕ)
    (hp : ∀ i, 1 ≤ p i) (ht : 2 ≤ t) (htw : t ≤ ω) (hreg : G.IsRegular)
    (hiso : Nonempty (G ≃g completeMultipartiteGraphFin p)) :
    G.cliqueSpectralRadius t =
      ((t : ℝ) / (G.cliqueNum : ℝ)) * ((G.cliqueNum.choose t : ℝ) ^ (1 / (t : ℝ))) *
        (#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
  have hω : 1 ≤ ω := by omega
  obtain ⟨e₀⟩ := hiso
  have : Nonempty V := ⟨e₀.symm ⟨⟨0, hω⟩, ⟨0, hp _⟩⟩⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G ω).mp
    ((dvd_card_and_iso_turanGraph_iff_isRegular_and_completeMultipartite G hω).mpr
      ⟨hreg, p, hp, ⟨e₀⟩⟩)
  have hωG : G.cliqueNum = ω := cliqueNum_eq_of_iso_completeEquipartite hm e
  have hcard_cl : #(G.cliqueFinset t) = #((completeEquipartiteGraph ω m).cliqueFinset t) := by
    have h := e.cliquePoly_eq t (fun _ ↦ (1 : ℝ))
    simp only [SimpleGraph.cliquePoly_def, Function.comp_def, Finset.prod_const_one,
      Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  rw [e.cliqueSpectralRadius_eq t, hωG, hcard_cl,
    cliqueSpectralRadius_completeEquipartiteGraph_eq_cliqueNum_bound hω hm (by omega : 1 ≤ t),
    cliqueNum_completeEquipartiteGraph ω hm]

/-- **Equality in the clique-number spectral bound (predicate form)**: every regular complete
multipartite finite simple graph `G` with `2 ≤ t ≤ G.cliqueNum` attains equality in
`cliqueSpectralRadius_le_cliqueNum_bound`. -/
theorem cliqueSpectralRadius_eq_cliqueNum_bound_of_isRegular_isCompleteMultipartite {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (htw : t ≤ G.cliqueNum) (hreg : G.IsRegular) (hcm : G.IsCompleteMultipartite) :
    G.cliqueSpectralRadius t =
      ((t : ℝ) / (G.cliqueNum : ℝ)) * ((G.cliqueNum.choose t : ℝ) ^ (1 / (t : ℝ))) *
        (#(G.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
  have : Nonempty V := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨v, _⟩ := Finset.card_pos.mp (hK.card_eq.symm ▸ by omega : 0 < K.card)
    exact ⟨v⟩
  classical
  let Q := Quotient hcm.setoid
  let ω := Fintype.card Q
  let eQ : Q ≃ Fin ω := Fintype.equivFin Q
  have hQ_ne : Nonempty Q := ⟨Quotient.mk hcm.setoid (Classical.arbitrary V)⟩
  have hω : 1 ≤ ω := Fintype.card_pos
  let p : Fin ω → ℕ := fun i ↦ Fintype.card {x : V // hcm.setoid.r (eQ.symm i).out x}
  have hp : ∀ i, 1 ≤ p i := fun i ↦ by
    have : Nonempty {x : V // hcm.setoid.r (eQ.symm i).out x} :=
      ⟨⟨(eQ.symm i).out, hcm.setoid.refl _⟩⟩
    exact Fintype.card_pos
  let ePart : ∀ c : Q, {x : V // hcm.setoid.r c.out x} ≃ Fin (p (eQ c)) := fun c ↦
    (Equiv.subtypeEquivRight fun x ↦ by rw [eQ.symm_apply_apply]).trans
      (Fintype.equivFin {x : V // hcm.setoid.r (eQ.symm (eQ c)).out x})
  let eSig : completeMultipartiteGraph (fun c : Q ↦ {x : V // hcm.setoid.r c.out x}) ≃g
      completeMultipartiteGraphFin p :=
    { eQ.sigmaCongr (β₂ := fun i ↦ Fin (p i)) ePart with
      map_rel_iff' := fun {u v} ↦ by
        change eQ u.1 ≠ eQ v.1 ↔ u.1 ≠ v.1
        exact eQ.injective.ne_iff }
  let eFin : G ≃g completeMultipartiteGraphFin p := hcm.iso.trans eSig
  obtain ⟨m, hm, ⟨eEq⟩⟩ := (dvd_card_and_iso_turanGraph_iff_iso_completeEquipartiteGraph G ω).mp
    ((dvd_card_and_iso_turanGraph_iff_isRegular_and_completeMultipartite G hω).mpr
      ⟨hreg, p, hp, ⟨eFin⟩⟩)
  have hωG : G.cliqueNum = ω := cliqueNum_eq_of_iso_completeEquipartite hm eEq
  exact cliqueSpectralRadius_eq_cliqueNum_bound_of_completeMultipartiteFin G p hp ht (hωG ▸ htw)
    hreg ⟨eFin⟩

/-- **Intended-domain sharpness witness**: `completeEquipartiteGraph 3 2` (`K_{2,2,2}`) has
`cliqueNum = 3`, is regular and complete multipartite, and attains equality `= 4` in
`cliqueSpectralRadius_le_cliqueNum_bound` at both `t = 2` and `t = 3`. -/
theorem thm_main_completeEquipartite_3_2_witness :
    let G := completeEquipartiteGraph 3 2
    G.cliqueNum = 3 ∧ G.IsRegular ∧ G.IsCompleteMultipartite ∧
      (G.cliqueSpectralRadius 2 = 4 ∧
        G.cliqueSpectralRadius 2 =
          ((2 : ℝ) / (G.cliqueNum : ℝ)) * ((G.cliqueNum.choose 2 : ℝ) ^ (1 / (2 : ℝ))) *
            (#(G.cliqueFinset 2) : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ))) ∧
      (G.cliqueSpectralRadius 3 = 4 ∧
        G.cliqueSpectralRadius 3 =
          ((3 : ℝ) / (G.cliqueNum : ℝ)) * ((G.cliqueNum.choose 3 : ℝ) ^ (1 / (3 : ℝ))) *
            (#(G.cliqueFinset 3) : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ))) := by
  intro G
  have hω : G.cliqueNum = 3 := cliqueNum_completeEquipartiteGraph 3 (by decide : 1 ≤ 2)
  have hreg : G.IsRegular := (isRegularOfDegree_completeEquipartiteGraph 3 2).isRegular
  have hcm : G.IsCompleteMultipartite := ⟨fun u v w huv hvw ↦ by simp_all [G]⟩
  have hρ2 : G.cliqueSpectralRadius 2 = 4 := by
    rw [cliqueSpectralRadius_completeEquipartiteGraph (by decide) (by decide) (by decide)]
    norm_num
  have hρ3 : G.cliqueSpectralRadius 3 = 4 := by
    rw [cliqueSpectralRadius_completeEquipartiteGraph (by decide) (by decide) (by decide)]
    norm_num
  have heq2 := cliqueSpectralRadius_eq_cliqueNum_bound_of_isRegular_isCompleteMultipartite G
    (t := 2) (by decide) (by omega) hreg hcm
  have heq3 := cliqueSpectralRadius_eq_cliqueNum_bound_of_isRegular_isCompleteMultipartite G
    (t := 3) (by decide) (by omega) hreg hcm
  exact ⟨hω, hreg, hcm, ⟨hρ2, heq2⟩, ⟨hρ3, heq3⟩⟩

end Papers.arxiv_2412_19481
