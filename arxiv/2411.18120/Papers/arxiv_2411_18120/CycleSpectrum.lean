module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Mednykh, I. A. Mednykh, G. K.
   Sokolova, "One can hear a discrete rectangular torus", arXiv:2411.18120 (v1),
   https://arxiv.org/abs/2411.18120v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.LaplacianSpectrum
public import Papers.arxiv_2411_18120.CycleGraph

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Laplacian Spectrum and Algebraic Connectivity of Cyclic Multigraphs

Formalization of the cyclic-graph spectral formulas from Section 2.5 of
A. D. Mednykh, I. A. Mednykh, and G. K. Sokolova,
"One can hear a discrete rectangular torus" (`arXiv:2411.18120v1`):

1. **Cyclic Laplacian operator (`cycleMultigraph_lapMatrix_mulVec_apply`)**:
   - For every `m ≥ 2` (including the `2`-edge digon `m = 2`), the combinatorial Laplacian of
     `cycleMultigraph m` acts on `x : V(cycleMultigraph m) → ℝ` by the discrete second difference
     `(L(C_m) x)_v = 2 x_v - x_{v + 1} - x_{v - 1}`.
2. **Discrete trigonometric orthonormal eigenbasis (`cycleEigenBasis`)**:
   - Using character orthogonality on `ZMod m` (`ZMod.stdAddChar`), constructs an explicit real
     orthonormal eigenbasis of `EuclideanSpace ℝ V(cycleMultigraph m)` indexed by `j : Fin m` with
     eigenvalues `4 * sin²(π j / m)`.
3. **Laplacian spectrum, theta function, and algebraic connectivity**:
   - Characteristic polynomial factorization `charpoly_cycleMultigraph`:
     `det (λ I - L(C_m)) = ∏ j : Fin m, (λ - 4 sin²(π j / m))`.
   - Heat-kernel theta series `thetaSeries_cycleMultigraph`:
     `Θ_{C_m}(t) = ∑ j : Fin m, exp(-4 sin²(π j / m) * t)`.
   - Algebraic connectivity `algebraicConnectivity_cycleMultigraph`:
     `a(C_m) = 4 sin²(π / m)` for every `m ≥ 2`.

## Main declarations

* `Papers.arxiv_2411_18120.cycleMultigraph_lapMatrix_mulVec_apply`,
  `Papers.arxiv_2411_18120.cycleEigenBasis`,
  `Papers.arxiv_2411_18120.cycleMultigraph_lapMatrix_mulVec_eigenBasis`,
  `Papers.arxiv_2411_18120.charpoly_cycleMultigraph`,
  `Papers.arxiv_2411_18120.laplacianPoly_cycleMultigraph`,
  `Papers.arxiv_2411_18120.thetaSeries_cycleMultigraph`,
  `Papers.arxiv_2411_18120.algebraicConnectivity_cycleMultigraph`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph Matrix Polynomial InnerProductSpace

namespace Papers.arxiv_2411_18120

private def cycleVertexEquiv (m : ℕ) : V(cycleMultigraph m) ≃ Fin m where
  toFun v := v.1
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private lemma cycleMultigraph_isLink_iff_fin {m : ℕ} [NeZero m] (hm : 2 ≤ m) (e v u : Fin m) :
    (cycleMultigraph m).IsLink e v u ↔ (e = v ∧ u = v + 1) ∨ (e = v - 1 ∧ u = v - 1) := by
  rw [cycleMultigraph_isLink, cycleNext_eq_add_one hm]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨h1, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h1.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨(sub_add_cancel v 1).symm, rfl⟩

/-- For every `m ≥ 2` (including `m = 2`), the combinatorial Laplacian of `cycleMultigraph m`
acts on any vertex vector `x : V(cycleMultigraph m) → ℝ` by
`(L(C_m) x)_v = 2 * x_v - x_{v + 1} - x_{v - 1}`. -/
theorem cycleMultigraph_lapMatrix_mulVec_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (x : V(cycleMultigraph m) → ℝ) (v : Fin m) :
    ((cycleMultigraph m).lapMatrix *ᵥ x) ⟨v, Set.mem_univ v⟩ =
      2 * x ⟨v, Set.mem_univ v⟩ -
        x ⟨v + 1, Set.mem_univ _⟩ - x ⟨v - 1, Set.mem_univ _⟩ := by
  classical
  rw [(cycleMultigraph m).lapMatrix_mulVec_apply x ⟨v, Set.mem_univ v⟩,
    ← Equiv.sum_comp (cycleVertexEquiv m).symm]
  have hne : v ≠ v - 1 := by
    intro h
    have h1 : (1 : Fin m) = 0 := by simpa using sub_eq_zero.mpr h.symm
    have hv := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
  have hmult : ∀ u : Fin m,
      ({e : Fin m | (cycleMultigraph m).IsLink e v u}.ncard : ℝ) =
        (if u = v + 1 then (1 : ℝ) else 0) + (if u = v - 1 then (1 : ℝ) else 0) := fun u ↦ by
    have hset : {e : Fin m | (cycleMultigraph m).IsLink e v u} =
        {e : Fin m | e = v ∧ u = v + 1} ∪ {e : Fin m | e = v - 1 ∧ u = v - 1} :=
      Set.ext fun e ↦ cycleMultigraph_isLink_iff_fin hm e v u
    have hdisj : Disjoint {e : Fin m | e = v ∧ u = v + 1}
        {e : Fin m | e = v - 1 ∧ u = v - 1} :=
      Set.disjoint_left.mpr fun e ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Nat.cast_add]
    congr 1
    · by_cases hu : u = v + 1
      · subst hu
        have hs : {e : Fin m | e = v ∧ v + 1 = v + 1} = {v} := by ext e; simp
        rw [hs, Set.ncard_singleton, Nat.cast_one, ite_eq_left rfl]
      · have hs : {e : Fin m | e = v ∧ u = v + 1} = ∅ := by ext e; simp [hu]
        rw [hs, Set.ncard_empty, Nat.cast_zero, ite_eq_right hu]
    · by_cases hu : u = v - 1
      · subst hu
        have hs : {e : Fin m | e = v - 1 ∧ v - 1 = v - 1} = {v - 1} := by ext e; simp
        rw [hs, Set.ncard_singleton, Nat.cast_one, ite_eq_left rfl]
      · have hs : {e : Fin m | e = v - 1 ∧ u = v - 1} = ∅ := by ext e; simp [hu]
        rw [hs, Set.ncard_empty, Nat.cast_zero, ite_eq_right hu]
  simp only [cycleVertexEquiv, Equiv.coe_fn_symm_mk]
  simp_rw [hmult, add_mul, Finset.sum_add_distrib]
  have hs1 : (∑ u : Fin m, (if u = v + 1 then (1 : ℝ) else 0) *
      (x ⟨v, Set.mem_univ v⟩ - x ⟨u, Set.mem_univ u⟩)) =
      x ⟨v, Set.mem_univ v⟩ - x ⟨v + 1, Set.mem_univ _⟩ := by
    rw [Finset.sum_eq_single (v + 1) (fun u _ hu ↦ by simp [hu]) (by simp)]
    simp
  have hs2 : (∑ u : Fin m, (if u = v - 1 then (1 : ℝ) else 0) *
      (x ⟨v, Set.mem_univ v⟩ - x ⟨u, Set.mem_univ u⟩)) =
      x ⟨v, Set.mem_univ v⟩ - x ⟨v - 1, Set.mem_univ _⟩ := by
    rw [Finset.sum_eq_single (v - 1) (fun u _ hu ↦ by simp [hu]) (by simp)]
    simp
  rw [hs1, hs2]; ring

private lemma sum_stdAddChar_zmod (m : ℕ) [NeZero m] (t : ZMod m) :
    ∑ v : ZMod m, (ZMod.stdAddChar (t * v) : ℂ) = if t = 0 then (m : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m ht)

private lemma stdAddChar_mul_eq_exp {m : ℕ} [NeZero m] (t : ℤ) (v : ZMod m) :
    (ZMod.stdAddChar ((t : ZMod m) * v) : ℂ) =
      Complex.exp (((2 * Real.pi * (t : ℝ) * (v.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hcast : ((t : ZMod m) * v) = (((t * (v.val : ℤ)) : ℤ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma sum_cos_fin {m : ℕ} (hm : 2 ≤ m) (t : ℤ) :
    ∑ v : Fin m, Real.cos (2 * Real.pi * (t : ℝ) * (v.val : ℝ) / (m : ℝ)) =
      if (t : ZMod m) = 0 then (m : ℝ) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
  have hre := congrArg Complex.re (sum_stdAddChar_zmod (n + 2) (t : ZMod (n + 2)))
  rw [Complex.re_sum] at hre
  have hsum :
      (∑ v : Fin (n + 2), Real.cos (2 * Real.pi * (t : ℝ) * (v.val : ℝ) / ((n + 2 : ℕ) : ℝ))) =
        ∑ v : ZMod (n + 2), (ZMod.stdAddChar ((t : ZMod (n + 2)) * v) : ℂ).re := by
    refine Fintype.sum_equiv (ZMod.finEquiv (n + 2)).toEquiv
      (fun v : Fin (n + 2) ↦ Real.cos (2 * Real.pi * (t : ℝ) * (v.val : ℝ) / ((n + 2 : ℕ) : ℝ)))
      (fun v : ZMod (n + 2) ↦ (ZMod.stdAddChar ((t : ZMod (n + 2)) * v) : ℂ).re) fun v ↦ ?_
    rw [stdAddChar_mul_eq_exp t ((ZMod.finEquiv (n + 2)).toEquiv v), Complex.exp_ofReal_mul_I_re]
    rfl
  rw [hsum, hre]
  split_ifs <;> simp

private lemma sum_sin_fin {m : ℕ} (hm : 2 ≤ m) (t : ℤ) :
    ∑ v : Fin m, Real.sin (2 * Real.pi * (t : ℝ) * (v.val : ℝ) / (m : ℝ)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
  have him := congrArg Complex.im (sum_stdAddChar_zmod (n + 2) (t : ZMod (n + 2)))
  rw [Complex.im_sum] at him
  have hsum :
      (∑ v : Fin (n + 2), Real.sin (2 * Real.pi * (t : ℝ) * (v.val : ℝ) / ((n + 2 : ℕ) : ℝ))) =
        ∑ v : ZMod (n + 2), (ZMod.stdAddChar ((t : ZMod (n + 2)) * v) : ℂ).im := by
    refine Fintype.sum_equiv (ZMod.finEquiv (n + 2)).toEquiv
      (fun v : Fin (n + 2) ↦ Real.sin (2 * Real.pi * (t : ℝ) * (v.val : ℝ) / ((n + 2 : ℕ) : ℝ)))
      (fun v : ZMod (n + 2) ↦ (ZMod.stdAddChar ((t : ZMod (n + 2)) * v) : ℂ).im) fun v ↦ ?_
    rw [stdAddChar_mul_eq_exp t ((ZMod.finEquiv (n + 2)).toEquiv v), Complex.exp_ofReal_mul_I_im]
    rfl
  rw [hsum, him]
  split_ifs <;> simp

private noncomputable def cMode (m k : ℕ) (v : Fin m) : ℝ :=
  Real.cos (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / (m : ℝ))

private noncomputable def sMode (m k : ℕ) (v : Fin m) : ℝ :=
  Real.sin (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / (m : ℝ))

private lemma int_cast_zmod_ne_zero {m : ℕ} {t : ℤ}
    (h : ¬ (m : ℤ) ∣ t) : (t : ZMod m) ≠ 0 :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mp h

private lemma int_cast_zmod_eq_zero {m : ℕ} {t : ℤ}
    (h : (m : ℤ) ∣ t) : (t : ZMod m) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mpr h

private lemma int_eq_zero_of_bounds_of_dvd {m : ℕ} (t : ℤ)
    (hlo : -(m : ℤ) < t) (hhi : t < (m : ℤ)) (hdvd : (m : ℤ) ∣ t) : t = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : q = 0 := by nlinarith
  simp [hq]

private lemma cMode_mul_sMode_eq {m : ℕ} (k₁ k₂ : ℕ) (v : Fin m) :
    cMode m k₁ v * sMode m k₂ v =
      (1 / 2 : ℝ) *
        (Real.sin (2 * Real.pi * (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ)) -
         Real.sin (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ))) := by
  dsimp [cMode, sMode]
  set a : ℝ := 2 * Real.pi * (k₁ : ℝ) * (v.val : ℝ) / (m : ℝ)
  set b : ℝ := 2 * Real.pi * (k₂ : ℝ) * (v.val : ℝ) / (m : ℝ)
  have h1 : 2 * Real.pi * (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ) = a + b := by
    dsimp [a, b]; push_cast; ring
  have h2 : 2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ) = a - b := by
    dsimp [a, b]; push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma cMode_mul_cMode_eq {m : ℕ} (k₁ k₂ : ℕ) (v : Fin m) :
    cMode m k₁ v * cMode m k₂ v =
      (1 / 2 : ℝ) *
        (Real.cos (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ)) +
         Real.cos (2 * Real.pi * (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ))) := by
  dsimp [cMode]
  set a : ℝ := 2 * Real.pi * (k₁ : ℝ) * (v.val : ℝ) / (m : ℝ)
  set b : ℝ := 2 * Real.pi * (k₂ : ℝ) * (v.val : ℝ) / (m : ℝ)
  have h1 : 2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ) = a - b := by
    dsimp [a, b]; push_cast; ring
  have h2 : 2 * Real.pi * (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ) = a + b := by
    dsimp [a, b]; push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma sMode_mul_sMode_eq {m : ℕ} (k₁ k₂ : ℕ) (v : Fin m) :
    sMode m k₁ v * sMode m k₂ v =
      (1 / 2 : ℝ) *
        (Real.cos (2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ)) -
         Real.cos (2 * Real.pi * (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ))) := by
  dsimp [sMode]
  set a : ℝ := 2 * Real.pi * (k₁ : ℝ) * (v.val : ℝ) / (m : ℝ)
  set b : ℝ := 2 * Real.pi * (k₂ : ℝ) * (v.val : ℝ) / (m : ℝ)
  have h1 : 2 * Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ) = a - b := by
    dsimp [a, b]; push_cast; ring
  have h2 : 2 * Real.pi * (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * (v.val : ℝ) / (m : ℝ) = a + b := by
    dsimp [a, b]; push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma sum_cMode_mul_sMode {m : ℕ} (hm : 2 ≤ m) (k₁ k₂ : ℕ) :
    ∑ v : Fin m, cMode m k₁ v * sMode m k₂ v = 0 := by
  simp_rw [cMode_mul_sMode_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_sin_fin hm]
  ring

private lemma sum_cMode_mul_cMode_ne {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ : ℕ}
    (hk₁ : 2 * k₁ ≤ m) (hk₂ : 2 * k₂ ≤ m) (hne : k₁ ≠ k₂) :
    ∑ v : Fin m, cMode m k₁ v * cMode m k₂ v = 0 := by
  let _ : NeZero m := ⟨by omega⟩
  have hsub_ne : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ZMod m) ≠ 0 :=
    int_cast_zmod_ne_zero fun hdvd ↦
      hne (by
        have h0 := int_eq_zero_of_bounds_of_dvd ((k₁ : ℤ) - (k₂ : ℤ)) (by omega) (by omega) hdvd
        omega)
  have hadd_ne : (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ZMod m) ≠ 0 :=
    int_cast_zmod_ne_zero fun hdvd ↦ by
      have h0 := int_eq_zero_of_bounds_of_dvd ((k₁ : ℤ) + (k₂ : ℤ)) (by omega) (by omega) hdvd
      omega
  simp_rw [cMode_mul_cMode_eq, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_fin hm,
    ite_eq_right hsub_ne, ite_eq_right hadd_ne]
  ring

private lemma sum_sMode_mul_sMode_ne {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ : ℕ}
    (hk₁ : 2 * k₁ < m) (hk₂ : 2 * k₂ < m) (hne : k₁ ≠ k₂) :
    ∑ v : Fin m, sMode m k₁ v * sMode m k₂ v = 0 := by
  let _ : NeZero m := ⟨by omega⟩
  have hsub_ne : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ZMod m) ≠ 0 :=
    int_cast_zmod_ne_zero fun hdvd ↦
      hne (by
        have h0 := int_eq_zero_of_bounds_of_dvd ((k₁ : ℤ) - (k₂ : ℤ)) (by omega) (by omega) hdvd
        omega)
  have hadd_ne : (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ZMod m) ≠ 0 :=
    int_cast_zmod_ne_zero fun hdvd ↦ by
      have h0 := int_eq_zero_of_bounds_of_dvd ((k₁ : ℤ) + (k₂ : ℤ)) (by omega) (by omega) hdvd
      omega
  simp_rw [sMode_mul_sMode_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_cos_fin hm,
    ite_eq_right hsub_ne, ite_eq_right hadd_ne]
  ring

private lemma sum_cMode_sq_zero_or_half {m k : ℕ} (hm : 2 ≤ m) (hk : k = 0 ∨ 2 * k = m) :
    ∑ v : Fin m, cMode m k v * cMode m k v = (m : ℝ) := by
  let _ : NeZero m := ⟨by omega⟩
  have h0 : (((k : ℤ) - (k : ℤ) : ℤ) : ZMod m) = 0 := by simp
  have h2k : (((k : ℤ) + (k : ℤ) : ℤ) : ZMod m) = 0 :=
    int_cast_zmod_eq_zero (hk.elim (fun h ↦ by subst h; simp) (fun h ↦ ⟨(1 : ℤ), by omega⟩))
  simp_rw [cMode_mul_cMode_eq, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_fin hm,
    ite_eq_left h0, ite_eq_left h2k]
  ring

private lemma sum_cMode_sq_interior {m k : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k) (hk2 : 2 * k < m) :
    ∑ v : Fin m, cMode m k v * cMode m k v = (m : ℝ) / 2 := by
  let _ : NeZero m := ⟨by omega⟩
  have h0 : (((k : ℤ) - (k : ℤ) : ℤ) : ZMod m) = 0 := by simp
  have h2k : (((k : ℤ) + (k : ℤ) : ℤ) : ZMod m) ≠ 0 :=
    int_cast_zmod_ne_zero fun hdvd ↦ by
      have h := int_eq_zero_of_bounds_of_dvd ((k : ℤ) + (k : ℤ)) (by omega) (by omega) hdvd
      omega
  simp_rw [cMode_mul_cMode_eq, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_fin hm,
    ite_eq_left h0, ite_eq_right h2k]
  ring

private lemma sum_sMode_sq_interior {m k : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k) (hk2 : 2 * k < m) :
    ∑ v : Fin m, sMode m k v * sMode m k v = (m : ℝ) / 2 := by
  let _ : NeZero m := ⟨by omega⟩
  have h0 : (((k : ℤ) - (k : ℤ) : ℤ) : ZMod m) = 0 := by simp
  have h2k : (((k : ℤ) + (k : ℤ) : ℤ) : ZMod m) ≠ 0 :=
    int_cast_zmod_ne_zero fun hdvd ↦ by
      have h := int_eq_zero_of_bounds_of_dvd ((k : ℤ) + (k : ℤ)) (by omega) (by omega) hdvd
      omega
  simp_rw [sMode_mul_sMode_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_cos_fin hm,
    ite_eq_left h0, ite_eq_right h2k]
  ring

private noncomputable def cycleRawVec (m : ℕ) (j v : Fin m) : ℝ :=
  if 2 * j.val = 0 ∨ 2 * j.val = m then
    (1 / Real.sqrt (m : ℝ)) * cMode m j.val v
  else if 2 * j.val < m then
    Real.sqrt (2 / (m : ℝ)) * cMode m j.val v
  else
    Real.sqrt (2 / (m : ℝ)) * sMode m (m - j.val) v

private lemma cycleRawVec_of_zero_or_half {m : ℕ} (j v : Fin m)
    (h : 2 * j.val = 0 ∨ 2 * j.val = m) :
    cycleRawVec m j v = (1 / Real.sqrt (m : ℝ)) * cMode m j.val v :=
  ite_eq_left h

private lemma cycleRawVec_of_lt {m : ℕ} (j v : Fin m) (hj0 : 0 < j.val) (h : 2 * j.val < m) :
    cycleRawVec m j v = Real.sqrt (2 / (m : ℝ)) * cMode m j.val v := by
  rw [cycleRawVec, ite_eq_right (by omega), ite_eq_left h]

private lemma cycleRawVec_of_gt {m : ℕ} (j v : Fin m) (h : m < 2 * j.val) :
    cycleRawVec m j v = Real.sqrt (2 / (m : ℝ)) * sMode m (m - j.val) v := by
  rw [cycleRawVec, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma sum_cycleRawVec_mul {m : ℕ} (hm : 2 ≤ m) (j₁ j₂ : Fin m) :
    ∑ v : Fin m, cycleRawVec m j₁ v * cycleRawVec m j₂ v = if j₁ = j₂ then 1 else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_m : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) * (m : ℝ) = 1 := by
    have h1 : Real.sqrt (m : ℝ) ≠ 0 := by positivity
    field_simp
    exact (Real.sq_sqrt hm_pos.le).symm
  have hsq_2m : Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 := by
    rw [Real.mul_self_sqrt (by positivity)]
    field_simp
  have hcases : ∀ j : Fin m,
      (2 * j.val = 0 ∨ 2 * j.val = m) ∨ (0 < j.val ∧ 2 * j.val < m) ∨ m < 2 * j.val :=
    fun j ↦ by omega
  by_cases heq : j₁ = j₂
  · subst heq
    rw [ite_eq_left rfl]
    rcases hcases j₁ with h | h | h
    · simp_rw [cycleRawVec_of_zero_or_half j₁ _ h,
        show ∀ v : Fin m,
          ((1 / Real.sqrt m) * cMode m j₁.val v) * ((1 / Real.sqrt m) * cMode m j₁.val v) =
          (1 / Real.sqrt m) * (1 / Real.sqrt m) * (cMode m j₁.val v * cMode m j₁.val v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_sq_zero_or_half hm (by omega), hsq_m]
    · simp_rw [cycleRawVec_of_lt j₁ _ h.1 h.2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * cMode m j₁.val v) * (Real.sqrt (2 / m) * cMode m j₁.val v) =
          Real.sqrt (2 / m) * Real.sqrt (2 / m) * (cMode m j₁.val v * cMode m j₁.val v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_sq_interior hm h.1 h.2, hsq_2m]
    · simp_rw [cycleRawVec_of_gt j₁ _ h,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * sMode m (m - j₁.val) v) *
            (Real.sqrt (2 / m) * sMode m (m - j₁.val) v) =
          Real.sqrt (2 / m) * Real.sqrt (2 / m) *
            (sMode m (m - j₁.val) v * sMode m (m - j₁.val) v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      have := j₁.isLt
      rw [sum_sMode_sq_interior hm (by omega) (by omega), hsq_2m]
  · rw [ite_eq_right heq]
    have hval_ne : j₁.val ≠ j₂.val := Fin.val_ne_of_ne heq
    rcases hcases j₁ with h1 | h1 | h1 <;> rcases hcases j₂ with h2 | h2 | h2
    · simp_rw [cycleRawVec_of_zero_or_half j₁ _ h1, cycleRawVec_of_zero_or_half j₂ _ h2,
        show ∀ v : Fin m,
          ((1 / Real.sqrt m) * cMode m j₁.val v) * ((1 / Real.sqrt m) * cMode m j₂.val v) =
          (1 / Real.sqrt m) * (1 / Real.sqrt m) * (cMode m j₁.val v * cMode m j₂.val v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_cMode_ne hm (by omega) (by omega) hval_ne, mul_zero]
    · simp_rw [cycleRawVec_of_zero_or_half j₁ _ h1, cycleRawVec_of_lt j₂ _ h2.1 h2.2,
        show ∀ v : Fin m,
          ((1 / Real.sqrt m) * cMode m j₁.val v) * (Real.sqrt (2 / m) * cMode m j₂.val v) =
          (1 / Real.sqrt m) * Real.sqrt (2 / m) * (cMode m j₁.val v * cMode m j₂.val v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_cMode_ne hm (by omega) h2.2.le hval_ne, mul_zero]
    · simp_rw [cycleRawVec_of_zero_or_half j₁ _ h1, cycleRawVec_of_gt j₂ _ h2,
        show ∀ v : Fin m,
          ((1 / Real.sqrt m) * cMode m j₁.val v) * (Real.sqrt (2 / m) * sMode m (m - j₂.val) v) =
          (1 / Real.sqrt m) * Real.sqrt (2 / m) * (cMode m j₁.val v * sMode m (m - j₂.val) v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_sMode hm, mul_zero]
    · simp_rw [cycleRawVec_of_lt j₁ _ h1.1 h1.2, cycleRawVec_of_zero_or_half j₂ _ h2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * cMode m j₁.val v) * ((1 / Real.sqrt m) * cMode m j₂.val v) =
          Real.sqrt (2 / m) * (1 / Real.sqrt m) * (cMode m j₁.val v * cMode m j₂.val v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_cMode_ne hm h1.2.le (by omega) hval_ne, mul_zero]
    · simp_rw [cycleRawVec_of_lt j₁ _ h1.1 h1.2, cycleRawVec_of_lt j₂ _ h2.1 h2.2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * cMode m j₁.val v) * (Real.sqrt (2 / m) * cMode m j₂.val v) =
          Real.sqrt (2 / m) * Real.sqrt (2 / m) * (cMode m j₁.val v * cMode m j₂.val v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_cMode_ne hm h1.2.le h2.2.le hval_ne, mul_zero]
    · simp_rw [cycleRawVec_of_lt j₁ _ h1.1 h1.2, cycleRawVec_of_gt j₂ _ h2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * cMode m j₁.val v) * (Real.sqrt (2 / m) * sMode m (m - j₂.val) v) =
          Real.sqrt (2 / m) * Real.sqrt (2 / m) * (cMode m j₁.val v * sMode m (m - j₂.val) v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_sMode hm, mul_zero]
    · simp_rw [cycleRawVec_of_gt j₁ _ h1, cycleRawVec_of_zero_or_half j₂ _ h2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * sMode m (m - j₁.val) v) * ((1 / Real.sqrt m) * cMode m j₂.val v) =
          Real.sqrt (2 / m) * (1 / Real.sqrt m) * (cMode m j₂.val v * sMode m (m - j₁.val) v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_sMode hm, mul_zero]
    · simp_rw [cycleRawVec_of_gt j₁ _ h1, cycleRawVec_of_lt j₂ _ h2.1 h2.2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * sMode m (m - j₁.val) v) * (Real.sqrt (2 / m) * cMode m j₂.val v) =
          Real.sqrt (2 / m) * Real.sqrt (2 / m) * (cMode m j₂.val v * sMode m (m - j₁.val) v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_cMode_mul_sMode hm, mul_zero]
    · have := j₁.isLt; have := j₂.isLt
      have hk_ne : m - j₁.val ≠ m - j₂.val := by omega
      simp_rw [cycleRawVec_of_gt j₁ _ h1, cycleRawVec_of_gt j₂ _ h2,
        show ∀ v : Fin m,
          (Real.sqrt (2 / m) * sMode m (m - j₁.val) v) *
            (Real.sqrt (2 / m) * sMode m (m - j₂.val) v) =
          Real.sqrt (2 / m) * Real.sqrt (2 / m) *
            (sMode m (m - j₁.val) v * sMode m (m - j₂.val) v)
          from fun _ ↦ by ring, ← Finset.mul_sum]
      rw [sum_sMode_mul_sMode_ne hm (by omega) (by omega) hk_ne, mul_zero]

private noncomputable def cycleEigenVec (m : ℕ) (j : Fin m) :
    EuclideanSpace ℝ V(cycleMultigraph m) :=
  WithLp.toLp 2 fun v : V(cycleMultigraph m) ↦ cycleRawVec m j v.1

private lemma cycleEigenOrthonormal {m : ℕ} (hm : 2 ≤ m) :
    Orthonormal ℝ (cycleEigenVec m) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  rw [PiLp.inner_apply]
  have hterm : ∀ v : V(cycleMultigraph m),
      ⟪cycleEigenVec m j₁ v, cycleEigenVec m j₂ v⟫_ℝ =
        cycleRawVec m j₂ v.1 * cycleRawVec m j₁ v.1 := fun v ↦ by
    simp [RCLike.inner_apply, cycleEigenVec]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (cycleVertexEquiv m).symm]
  simp only [cycleVertexEquiv, Equiv.coe_fn_symm_mk]
  simpa only [mul_comm (cycleRawVec m j₂ _)] using sum_cycleRawVec_mul hm j₁ j₂

/-- Explicit real orthonormal eigenbasis of `EuclideanSpace ℝ V(cycleMultigraph m)` (`m ≥ 2`),
indexed by `Fin m`. -/
noncomputable def cycleEigenBasis (m : ℕ) (hm : 2 ≤ m) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ V(cycleMultigraph m)) :=
  OrthonormalBasis.mk (cycleEigenOrthonormal hm)
    ((cycleEigenOrthonormal hm).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, fintype_card_vertexSet_cycleMultigraph, Fintype.card_fin])).ge

private lemma cycleEigenBasis_apply {m : ℕ} (hm : 2 ≤ m) (j : Fin m) (u : Fin m) :
    (⇑(cycleEigenBasis m hm j) : V(cycleMultigraph m) → ℝ) ⟨u, Set.mem_univ u⟩ =
      cycleRawVec m j u := by
  have h : ⇑(cycleEigenBasis m hm j) = cycleEigenVec m j := by
    rw [cycleEigenBasis, OrthonormalBasis.coe_mk]
  rw [h]
  rfl

private lemma cMode_eq_cos {m k : ℕ} (w : Fin m) :
    cMode m k w = Real.cos ((2 * Real.pi * (k : ℝ) / (m : ℝ)) * (w.val : ℝ)) := by
  simp only [cMode, div_mul_eq_mul_div]

private lemma sMode_eq_sin {m k : ℕ} (w : Fin m) :
    sMode m k w = Real.sin ((2 * Real.pi * (k : ℝ) / (m : ℝ)) * (w.val : ℝ)) := by
  simp only [sMode, div_mul_eq_mul_div]

private lemma val_zero_sub_one {m : ℕ} (hm : 2 ≤ m) :
    let _ : NeZero m := ⟨by omega⟩
    (0 - 1 : Fin m).val = m - 1 := by
  dsimp only
  let _ : NeZero m := ⟨by omega⟩
  have h : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [← eq_sub_of_add_eq h]

private lemma cMode_second_diff {m k : ℕ} (hm : 2 ≤ m) (v : Fin m) :
    let _ : NeZero m := ⟨by omega⟩
    2 * cMode m k v - cMode m k (v + 1) - cMode m k (v - 1) =
      (4 * Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) ^ 2) * cMode m k v := by
  dsimp only
  let _ : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  have hplus : cMode m k (v + 1) = Real.cos (θ * (v.val : ℝ) + θ) := by
    rw [cMode_eq_cos]
    by_cases hv : v.val + 1 = m
    · have h0 : v + 1 = 0 := Fin.ext (by
        simp [Fin.val_add, hv, Nat.mod_eq_of_lt (by omega : 1 < m)])
      rw [h0, Fin.val_zero, Nat.cast_zero, mul_zero, Real.cos_zero]
      have harg : θ * (v.val : ℝ) + θ = (k : ℝ) * (2 * Real.pi) := by
        have hvm : (v.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hv
        calc
          θ * (v.val : ℝ) + θ = 2 * Real.pi * (k : ℝ) * ((v.val : ℝ) + 1) / (m : ℝ) := by
            dsimp [θ]; ring
          _ = 2 * Real.pi * (k : ℝ) * (m : ℝ) / (m : ℝ) := by rw [hvm]
          _ = (k : ℝ) * (2 * Real.pi) := by field_simp
      rw [harg, Real.cos_nat_mul_two_pi]
    · have hval : (v + 1).val = v.val + 1 := by
        have := v.isLt
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
          Nat.mod_eq_of_lt (by omega : v.val + 1 < m)]
      rw [hval, Nat.cast_add, Nat.cast_one]
      congr 1; ring
  have hminus : cMode m k (v - 1) = Real.cos (θ * (v.val : ℝ) - θ) := by
    rw [cMode_eq_cos]
    by_cases hv : v.val = 0
    · have h0 : v = 0 := Fin.ext hv
      rw [h0]
      have hm1 : ((0 - 1 : Fin m).val : ℝ) = (m : ℝ) - 1 := by
        have hval := val_zero_sub_one hm
        dsimp only at hval
        rw [hval, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm1, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub]
      have harg1 : θ * ((m : ℝ) - 1) = -θ + (k : ℝ) * (2 * Real.pi) := by
        dsimp [θ]; field_simp; ring
      rw [harg1, Real.cos_add_nat_mul_two_pi]
    · have hval : (v - 1).val = v.val - 1 := by
        rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hv)]
      rw [hval, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hv), Nat.cast_one]
      congr 1; ring
  rw [cMode_eq_cos v, hplus, hminus, Real.cos_add, Real.cos_sub]
  have hcos_sq : 1 - Real.cos θ = 2 * Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) ^ 2 := by
    have h2 : θ = 2 * (Real.pi * (k : ℝ) / (m : ℝ)) := by dsimp [θ]; ring
    rw [h2, Real.cos_two_mul']
    linear_combination -Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (m : ℝ))
  linear_combination 2 * Real.cos (θ * (v.val : ℝ)) * hcos_sq

private lemma sMode_second_diff {m k : ℕ} (hm : 2 ≤ m) (v : Fin m) :
    let _ : NeZero m := ⟨by omega⟩
    2 * sMode m k v - sMode m k (v + 1) - sMode m k (v - 1) =
      (4 * Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) ^ 2) * sMode m k v := by
  dsimp only
  let _ : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  have hplus : sMode m k (v + 1) = Real.sin (θ * (v.val : ℝ) + θ) := by
    rw [sMode_eq_sin]
    by_cases hv : v.val + 1 = m
    · have h0 : v + 1 = 0 := Fin.ext (by
        simp [Fin.val_add, hv, Nat.mod_eq_of_lt (by omega : 1 < m)])
      rw [h0, Fin.val_zero, Nat.cast_zero, mul_zero]
      have harg : θ * (v.val : ℝ) + θ = 0 + (k : ℝ) * (2 * Real.pi) := by
        have hvm : (v.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hv
        calc
          θ * (v.val : ℝ) + θ = 2 * Real.pi * (k : ℝ) * ((v.val : ℝ) + 1) / (m : ℝ) := by
            dsimp [θ]; ring
          _ = 2 * Real.pi * (k : ℝ) * (m : ℝ) / (m : ℝ) := by rw [hvm]
          _ = 0 + (k : ℝ) * (2 * Real.pi) := by field_simp; ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
    · have hval : (v + 1).val = v.val + 1 := by
        have := v.isLt
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
          Nat.mod_eq_of_lt (by omega : v.val + 1 < m)]
      rw [hval, Nat.cast_add, Nat.cast_one]
      congr 1; ring
  have hminus : sMode m k (v - 1) = Real.sin (θ * (v.val : ℝ) - θ) := by
    rw [sMode_eq_sin]
    by_cases hv : v.val = 0
    · have h0 : v = 0 := Fin.ext hv
      rw [h0]
      have hm1 : ((0 - 1 : Fin m).val : ℝ) = (m : ℝ) - 1 := by
        have hval := val_zero_sub_one hm
        dsimp only at hval
        rw [hval, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm1, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub]
      have harg1 : θ * ((m : ℝ) - 1) = -θ + (k : ℝ) * (2 * Real.pi) := by
        dsimp [θ]; field_simp; ring
      rw [harg1, Real.sin_add_nat_mul_two_pi]
    · have hval : (v - 1).val = v.val - 1 := by
        rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hv)]
      rw [hval, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hv), Nat.cast_one]
      congr 1; ring
  rw [sMode_eq_sin v, hplus, hminus, Real.sin_add, Real.sin_sub]
  have hcos_sq : 1 - Real.cos θ = 2 * Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) ^ 2 := by
    have h2 : θ = 2 * (Real.pi * (k : ℝ) / (m : ℝ)) := by dsimp [θ]; ring
    rw [h2, Real.cos_two_mul']
    linear_combination -Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (m : ℝ))
  linear_combination 2 * Real.sin (θ * (v.val : ℝ)) * hcos_sq

/-- Eigenvector equation for `cycleMultigraph m`: the `j`-th basis vector of `cycleEigenBasis m hm`
is an eigenvector of `(cycleMultigraph m).lapMatrix` with eigenvalue `4 * sin²(π j / m)`. -/
theorem cycleMultigraph_lapMatrix_mulVec_eigenBasis {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (cycleMultigraph m).lapMatrix *ᵥ ⇑(cycleEigenBasis m hm j) =
      (4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2) • ⇑(cycleEigenBasis m hm j) := by
  let _ : NeZero m := ⟨by omega⟩
  ext ⟨v, hv⟩
  have hv_eq : (⟨v, hv⟩ : V(cycleMultigraph m)) = ⟨v, Set.mem_univ v⟩ := rfl
  rw [hv_eq]
  have happ := cycleMultigraph_lapMatrix_mulVec_apply hm ⇑(cycleEigenBasis m hm j) v
  rw [happ, Pi.smul_apply, smul_eq_mul, cycleEigenBasis_apply hm j v,
    cycleEigenBasis_apply hm j (v + 1), cycleEigenBasis_apply hm j (v - 1)]
  dsimp only [cycleRawVec]
  split_ifs with h1 h2
  · have hdiff := cMode_second_diff hm (k := j.val) v
    dsimp only at hdiff
    linear_combination (1 / Real.sqrt (m : ℝ)) * hdiff
  · have hdiff := cMode_second_diff hm (k := j.val) v
    dsimp only at hdiff
    linear_combination Real.sqrt (2 / (m : ℝ)) * hdiff
  · have hdiff := sMode_second_diff hm (k := m - j.val) v
    dsimp only at hdiff
    have hsin : Real.sin (Real.pi * ((m - j.val : ℕ) : ℝ) / (m : ℝ)) =
        Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub j.isLt.le]
      have harg : Real.pi * ((m : ℝ) - (j.val : ℝ)) / (m : ℝ) =
          Real.pi - Real.pi * (j.val : ℝ) / (m : ℝ) := by field_simp
      rw [harg, Real.sin_pi_sub]
    rw [hsin] at hdiff
    linear_combination Real.sqrt (2 / (m : ℝ)) * hdiff

/-- Characteristic polynomial of the combinatorial Laplacian of `cycleMultigraph m` (`m ≥ 2`):
`det (X • I - L(C_m)) = ∏ j : Fin m, (X - C (4 * sin²(π j / m)))`. -/
theorem charpoly_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) :
    (cycleMultigraph m).lapMatrix.charpoly =
      ∏ j : Fin m,
        (Polynomial.X - Polynomial.C (4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2)) :=
  (cycleMultigraph m).charpoly_lapMatrix_eq_prod_of_orthonormalBasis
    (cycleEigenBasis m hm)
    (fun j : Fin m ↦ 4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2)
    (cycleMultigraph_lapMatrix_mulVec_eigenBasis hm)

/-- Signed Laplacian polynomial `χ(C_m, λ) = det (L(C_m) - λ I)` of `cycleMultigraph m` (`m ≥ 2`,
Section 2.1 & Section 2.5):
`χ(C_m, X) = ∏ j : Fin m, (C (4 * sin²(π j / m)) - X)`. -/
theorem laplacianPoly_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) :
    (cycleMultigraph m).laplacianPoly =
      ∏ j : Fin m,
        (Polynomial.C (4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2) - Polynomial.X) := by
  rw [Graph.laplacianPoly_eq_neg_one_pow_mul_charpoly, fintype_card_vertexSet_cycleMultigraph,
    charpoly_cycleMultigraph hm]
  have hneg : (-1 : ℝ[X]) ^ m = ∏ _j : Fin m, (-1 : ℝ[X]) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [hneg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Heat-kernel theta series of `cycleMultigraph m` (`m ≥ 2`):
`Θ_{C_m}(t) = ∑ j : Fin m, exp (-4 * sin²(π j / m) * t)`. -/
theorem thetaSeries_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    (cycleMultigraph m).thetaSeries t =
      ∑ j : Fin m, Real.exp (-(4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2) * t) :=
  (cycleMultigraph m).thetaSeries_eq_sum_of_orthonormalBasis
    (cycleEigenBasis m hm)
    (fun j : Fin m ↦ 4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2)
    (cycleMultigraph_lapMatrix_mulVec_eigenBasis hm) t

private lemma sin_pi_div_le_of_le_half {m a : ℕ} (hm : 2 ≤ m) (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ m) :
    Real.sin (Real.pi / (m : ℝ)) ≤ Real.sin (Real.pi * (a : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hle : Real.pi / (m : ℝ) ≤ Real.pi * (a : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right
      (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast ha1)) hm_pos.le
  have h2 : Real.pi * (a : ℝ) / (m : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have : 2 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha2
    nlinarith [Real.pi_pos]
  have h0 : 0 ≤ Real.pi * (a : ℝ) / (m : ℝ) := by positivity
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm_pos], le_trans hle h2⟩
    ⟨by linarith [Real.pi_pos], h2⟩ hle

private lemma four_mul_sin_sq_pi_div_le {m : ℕ} (hm : 2 ≤ m) {j : Fin m} (hj : j ≠ ⟨0, by omega⟩) :
    4 * Real.sin (Real.pi / (m : ℝ)) ^ 2 ≤
      4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
  have hj_lt : j.val < m := j.isLt
  have hsin1_nn : 0 ≤ Real.sin (Real.pi / (m : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m)))
  have hle_sin : Real.sin (Real.pi / (m : ℝ)) ≤
      Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) := by
    by_cases hhalf : 2 * j.val ≤ m
    · exact sin_pi_div_le_of_le_half hm hj0 hhalf
    · have hsin_sym : Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) =
          Real.sin (Real.pi * ((m - j.val : ℕ) : ℝ) / (m : ℝ)) := by
        rw [Nat.cast_sub hj_lt.le]
        have harg : Real.pi * ((m : ℝ) - (j.val : ℝ)) / (m : ℝ) =
            Real.pi - Real.pi * (j.val : ℝ) / (m : ℝ) := by field_simp
        rw [harg, Real.sin_pi_sub]
      rw [hsin_sym]
      exact sin_pi_div_le_of_le_half hm (by omega) (by omega)
  have hsq : Real.sin (Real.pi / (m : ℝ)) ^ 2 ≤
      Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) hle_sin
  linarith

/-- Algebraic connectivity (Fiedler value) of `cycleMultigraph m` (`m ≥ 2`):
`(cycleMultigraph m).algebraicConnectivity = 4 * sin²(π / m)`. -/
theorem algebraicConnectivity_cycleMultigraph {m : ℕ} (hm : 2 ≤ m) :
    (cycleMultigraph m).algebraicConnectivity = 4 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  refine (cycleMultigraph m).algebraicConnectivity_eq_of_orthonormalBasis
    (cycleEigenBasis m hm)
    (fun j : Fin m ↦ 4 * Real.sin (Real.pi * (j.val : ℝ) / (m : ℝ)) ^ 2)
    i₀ (4 * Real.sin (Real.pi / (m : ℝ)) ^ 2)
    (cycleMultigraph_lapMatrix_mulVec_eigenBasis hm)
    (by simp [i₀])
    (fun j hj ↦ four_mul_sin_sq_pi_div_le hm hj)
    ⟨i₁, fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv, by simp [i₁]⟩

end Papers.arxiv_2411_18120
