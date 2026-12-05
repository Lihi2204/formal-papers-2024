module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Milen Yakimov, "The
   restricted discrete Fourier transform", arXiv:2407.20379, https://arxiv.org/abs/2407.20379.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20379.Defs
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Dimension of `𝒞_a` and Commutation of `J` with `F_N`

Formalization of Propositions 2.1 and 2.2 in W. Riley Casper and Milen Yakimov, *The restricted
Discrete Fourier Transform* (`arXiv:2407.20379`):

1. **Consecutive-interval DFT minors and dimension of `𝒞_a` (Proposition 2.1)**:
   every square submatrix of the discrete Fourier matrix on consecutive discrete intervals is
   nonsingular (`det_dft_interval_submatrix_ne_zero`); consequently, for `0 ≤ a ≤ (N - 1) / 2`,
   `𝒞_a` is nontrivial iff `N ≤ 4 * a + 1` (`restrictedDFTSubspace_nontrivial_iff`), and when
   `N ≤ 4 * a + 2`, `dim 𝒞_a = 4 * a + 2 - N` (`finrank_restrictedDFTSubspace`).
2. **Commutation of `J_0`, `J_1`, and `J` with `F_N` (Proposition 2.2)**:
   `j0Op_comm_dft`, `j1Op_comm_dft`, `jOp_comm_dft`, and spatial reflection equivariance
   `jOp_comm_reflectOp`.

## Main declarations

* `det_dft_interval_submatrix_ne_zero`, `complEmbed`, `no_nonzero_compl_dft_compl`:
  nonsingularity of consecutive-interval DFT minors.
* `finrank_restrictedDFTSubspace`, `restrictedDFTSubspace_nontrivial_iff`: Proposition 2.1.
* `reflectOp`, `dft_comp_dft_eq_nsmul_reflectOp`, `j0Op_comm_dft`, `j1Op_comm_dft`,
  `jOp_comm_dft`, `jOp_comm_reflectOp`: Proposition 2.2 and reflection equivariance.

## Source correspondence

* `restricted-dft.tex` (`arXiv:2407.20379`):
  - Proposition 2.1 (`\label{pCa}`): `finrank_restrictedDFTSubspace`,
    `restrictedDFTSubspace_nontrivial_iff`.
  - Proposition 2.2 (`\label{pJFN-comm}`): `j0Op_comm_dft`, `j1Op_comm_dft`, `jOp_comm_dft`.
  - Section 2 (`\label{psimple spectrum}`): `no_nonzero_compl_dft_compl`.
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

/-! ### Consecutive-Interval DFT Minors and Dimension of `𝒞_a` (Proposition 2.1) -/

section IntervalVandermonde

/-- Any `m × m` submatrix of the `N × N` discrete Fourier matrix on consecutive residue classes
`j₀ + r` and `k₀ + c` (`0 ≤ r, c < m ≤ N`) has nonzero determinant. -/
theorem det_dft_interval_submatrix_ne_zero {N m : ℕ} [NeZero N] (hm : m ≤ N) (j₀ k₀ : ℤ) :
    (Matrix.of fun r c : Fin m ↦
      ZMod.stdAddChar (-(((j₀ + (r : ℤ) : ℤ) : ZMod N) *
        ((k₀ + (c : ℤ) : ℤ) : ZMod N)))).det ≠ 0 := by
  let dRow : Fin m → ℂ := fun r ↦ ZMod.stdAddChar (-(((r : ℤ) : ZMod N) * (k₀ : ZMod N)))
  let dCol : Fin m → ℂ := fun c ↦ ZMod.stdAddChar (-((j₀ : ZMod N) * ((c : ℤ) : ZMod N)))
  let v : Fin m → ℂ := fun c ↦ ZMod.stdAddChar (-((c : ℤ) : ZMod N))
  let α : ℂ := ZMod.stdAddChar (-((j₀ : ZMod N) * (k₀ : ZMod N)))
  have hmat :
      (Matrix.of fun r c : Fin m ↦
        ZMod.stdAddChar (-(((j₀ + (r : ℤ) : ℤ) : ZMod N) *
          ((k₀ + (c : ℤ) : ℤ) : ZMod N)))) =
        α • (Matrix.diagonal dRow * (Matrix.vandermonde v)ᵀ * Matrix.diagonal dCol) := by
    ext r c
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply, smul_eq_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, mul_ite, mul_zero]
    have hchar_pow :
        v c ^ (r : ℕ) = ZMod.stdAddChar (-(((r : ℤ) : ZMod N) * ((c : ℤ) : ZMod N))) := by
      simp only [v, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [hchar_pow]
    simp only [α, dRow, dCol, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  have hchar_ne : ∀ z : ZMod N, ZMod.stdAddChar z ≠ 0 := by
    intro z hz
    have h1 := (ZMod.stdAddChar (N := N)).norm_apply z
    rw [hz, norm_zero] at h1
    exact zero_ne_one h1
  have hv_inj : Function.Injective v := by
    intro c₁ c₂ h
    have h1 := ZMod.injective_stdAddChar (N := N) h
    have h2 : (((c₁ : ℤ) : ZMod N)) = ((c₂ : ℤ) : ZMod N) := neg_injective h1
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h2
    have habs : |(c₂ : ℤ) - (c₁ : ℤ)| < N := by
      have hc₁ : (c₁ : ℤ) < m := Nat.cast_lt.mpr c₁.2
      have hc₂ : (c₂ : ℤ) < m := Nat.cast_lt.mpr c₂.2
      have hmN : (m : ℤ) ≤ N := Nat.cast_le.mpr hm
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have hz : (c₂ : ℤ) - (c₁ : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd h2 habs
    exact Fin.ext (by omega)
  rw [hmat, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, Matrix.det_transpose]
  refine mul_ne_zero (pow_ne_zero _ (hchar_ne _)) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hchar_ne _
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  · exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ hchar_ne _

/-- Canonical enumeration of `[-a, a]'` by `Fin (N - (2 * a + 1))` sending `i ↦ a + 1 + i`. -/
def complEmbed (N a : ℕ) (i : Fin (N - (2 * a + 1))) : ZMod N :=
  Int.cast ((a : ℤ) + 1 + (i : ℤ))

theorem complEmbed_apply (N a : ℕ) (i : Fin (N - (2 * a + 1))) :
    complEmbed N a i = Int.cast ((a : ℤ) + 1 + (i : ℤ)) :=
  rfl

theorem complEmbed_injective {N a : ℕ} (ha : 2 * a + 1 ≤ N) :
    Function.Injective (complEmbed N a) := by
  intro i j hij
  have hcast : (Int.cast ((a : ℤ) + 1 + (i : ℤ)) : ZMod N) =
      Int.cast ((a : ℤ) + 1 + (j : ℤ)) := hij
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have hdiff : ((N : ℤ)) ∣ ((j : ℤ) - (i : ℤ)) := by
    convert hcast using 1
    ring
  have hi : (i : ℤ) < N - (2 * a + 1) := by have := i.2; omega
  have hj : (j : ℤ) < N - (2 * a + 1) := by have := j.2; omega
  have habs : |(j : ℤ) - (i : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hz := Int.eq_zero_of_abs_lt_dvd hdiff habs
  exact Fin.ext (by omega)

theorem complEmbed_mem_compl {N a : ℕ} (ha : 2 * a + 1 ≤ N) (i : Fin (N - (2 * a + 1))) :
    complEmbed N a i ∈ discreteIntervalCompl N a := by
  rw [mem_discreteIntervalCompl_iff, mem_discreteInterval_iff]
  rintro ⟨k, hlo, hhi, hxk⟩
  have hcast : (Int.cast ((a : ℤ) + 1 + (i : ℤ)) : ZMod N) = Int.cast k := hxk
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have hi : (i : ℤ) < N - (2 * a + 1) := by have := i.2; omega
  have habs : |k - ((a : ℤ) + 1 + (i : ℤ))| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hz := Int.eq_zero_of_abs_lt_dvd hcast habs
  omega

theorem range_complEmbed {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) :
    Set.range (complEmbed N a) = discreteIntervalCompl N a := by
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨i, rfl⟩
    exact complEmbed_mem_compl ha i
  · rw [Set.ncard_range_of_injective (complEmbed_injective ha), Nat.card_eq_fintype_card,
      Fintype.card_fin, ncard_discreteIntervalCompl ha]
  · exact Set.toFinite _

/-- Helper to reindex a sum over `ZMod N` supported on `Set.range f`
(for injective `f : Fin k → ZMod N`). -/
lemma sum_zmod_eq_sum_fin_of_support_subset_range {N k : ℕ} [NeZero N]
    {f : Fin k → ZMod N} (hf : Function.Injective f) (g : ZMod N → ℂ)
    (hg : ∀ x ∉ Set.range f, g x = 0) :
    ∑ x : ZMod N, g x = ∑ i : Fin k, g (f i) := by
  classical
  have hsub : ∑ x : ZMod N, g x = ∑ x ∈ Finset.univ.image f, g x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [Finset.mem_image] at hx
    exact hg x fun ⟨i, hi⟩ ↦ hx ⟨i, Finset.mem_univ _, hi⟩
  rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ hf h]

/-- When `a ≥ (N - 2) / 4` (`N ≤ 4 * a + 2`), no nonzero function supported on `[-a, a]'` has
Fourier transform supported on `[-a, a]'` (used in Proposition 2.4). -/
theorem no_nonzero_compl_dft_compl {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (ha4 : N ≤ 4 * a + 2) {f : ZMod N → ℂ}
    (hf : f ∈ supportSubspace N (discreteIntervalCompl N a))
    (hfhat : 𝓕 f ∈ supportSubspace N (discreteIntervalCompl N a)) :
    f = 0 := by
  set s := N - (2 * a + 1)
  have hs : s ≤ 2 * a + 1 := by omega
  have hsN : s ≤ N := by omega
  let M : Matrix (Fin s) (Fin s) ℂ :=
    Matrix.of fun r c : Fin s ↦
      ZMod.stdAddChar (-((intervalEmbed N a (Fin.castLE hs r)) * (complEmbed N a c)))
  have hdet : M.det ≠ 0 := by
    have hM : M = Matrix.of fun r c : Fin s ↦
        ZMod.stdAddChar (-(((-(a : ℤ) + (r : ℤ) : ℤ) : ZMod N) *
          (((a : ℤ) + 1 + (c : ℤ) : ℤ) : ZMod N))) := by
      ext r c
      simp only [M, Matrix.of_apply, intervalEmbed_apply, complEmbed, Fin.val_castLE]
      congr 2
      push_cast
      ring_nf
    rw [hM]
    exact det_dft_interval_submatrix_ne_zero hsN (-(a : ℤ)) ((a : ℤ) + 1)
  let v : Fin s → ℂ := fun c ↦ f (complEmbed N a c)
  have hMv : M.mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, v, Matrix.of_apply]
    have hmem_int : intervalEmbed N a (Fin.castLE hs r) ∈ discreteInterval N a := by
      rw [← range_intervalEmbed]
      exact ⟨Fin.castLE hs r, rfl⟩
    have hhat0 : 𝓕 f (intervalEmbed N a (Fin.castLE hs r)) = 0 :=
      hfhat _ (by simp [hmem_int])
    rw [ZMod.dft_apply] at hhat0
    have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (complEmbed_injective ha)
      (fun x ↦ ZMod.stdAddChar (-(x * intervalEmbed N a (Fin.castLE hs r))) • f x)
      (fun x hx ↦ by
        rw [range_complEmbed ha] at hx
        simp [hf x hx])
    rw [hsum] at hhat0
    refine Eq.trans ?_ hhat0
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mul_comm (complEmbed N a c)]
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
  funext x
  by_cases hx : x ∈ discreteIntervalCompl N a
  · rw [← range_complEmbed ha] at hx
    obtain ⟨c, rfl⟩ := hx
    exact congrFun hv0 c
  · exact hf x hx

private noncomputable def intervalToComplDFT (N a : ℕ) [NeZero N] :
    (Fin (2 * a + 1) → ℂ) →ₗ[ℂ] (Fin (N - (2 * a + 1)) → ℂ) where
  toFun u r :=
    ∑ c : Fin (2 * a + 1),
      ZMod.stdAddChar (-((intervalEmbed N a c) * (complEmbed N a r))) * u c
  map_add' u v := by ext r; simp [Finset.sum_add_distrib, mul_add]
  map_smul' α u := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring

private noncomputable def intervalToSubspaceEquiv (N a : ℕ) (ha : 2 * a + 1 ≤ N) :
    (Fin (2 * a + 1) → ℂ) ≃ₗ[ℂ] supportSubspace N (discreteInterval N a) where
  toFun u :=
    ⟨fun x ↦ by
      classical
      exact if hx : x ∈ discreteInterval N a then
        u ((Equiv.ofInjective (intervalEmbed N a) (intervalEmbed_injective ha)).symm
          ⟨x, by rwa [range_intervalEmbed]⟩)
      else 0,
     fun x hx ↦ by
      classical
      simp [hx]⟩
  invFun f c := f.1 (intervalEmbed N a c)
  map_add' u v := by
    classical
    ext x
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' α u := by
    classical
    ext x
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  left_inv u := by
    classical
    ext c
    have hc : intervalEmbed N a c ∈ discreteInterval N a := by
      rw [← range_intervalEmbed]; exact ⟨c, rfl⟩
    simp only [hc, dite_true, Equiv.ofInjective_symm_apply]
  right_inv f := by
    classical
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · simp only [hx, dite_true]
      exact congrArg f.1 (Equiv.apply_ofInjective_symm (intervalEmbed_injective ha)
        ⟨x, by rwa [range_intervalEmbed]⟩)
    · simp only [hx, dite_false, f.2 x hx]

private lemma intervalToComplDFT_eq_zero_iff {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (u : Fin (2 * a + 1) → ℂ) :
    intervalToComplDFT N a u = 0 ↔
      (intervalToSubspaceEquiv N a ha u : ZMod N → ℂ) ∈ restrictedDFTSubspace N a := by
  classical
  let f : ZMod N → ℂ := (intervalToSubspaceEquiv N a ha u : ZMod N → ℂ)
  have hf_supp : f ∈ supportSubspace N (discreteInterval N a) :=
    (intervalToSubspaceEquiv N a ha u).2
  have hval (r : Fin (N - (2 * a + 1))) :
      intervalToComplDFT N a u r = 𝓕 f (complEmbed N a r) := by
    simp only [intervalToComplDFT, LinearMap.coe_mk, AddHom.coe_mk, ZMod.dft_apply]
    have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha)
      (fun x ↦ ZMod.stdAddChar (-(x * complEmbed N a r)) • f x)
      (fun x hx ↦ by
        rw [range_intervalEmbed] at hx
        simp [hf_supp x hx])
    rw [hsum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : intervalEmbed N a c ∈ discreteInterval N a := by
      rw [← range_intervalEmbed]; exact ⟨c, rfl⟩
    simp only [smul_eq_mul, f, intervalToSubspaceEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, hc, dite_true, Equiv.ofInjective_symm_apply]
  constructor
  · intro h0
    refine ⟨hf_supp, fun x hx ↦ ?_⟩
    rw [← mem_discreteIntervalCompl_iff, ← range_complEmbed ha] at hx
    obtain ⟨r, rfl⟩ := hx
    change 𝓕 f (complEmbed N a r) = 0
    rw [← hval r, h0, Pi.zero_apply]
  · intro hres
    ext r
    rw [hval r, Pi.zero_apply]
    exact hres.2 _ (complEmbed_mem_compl ha r)

/-- Proposition 2.1 (dimension formula, equation (2.1)): for `0 ≤ a ≤ (N - 1) / 2` and
`a ≥ (N - 2) / 4` (`N ≤ 4 * a + 2`), `dim 𝒞_a = 4 * a + 2 - N`. -/
theorem finrank_restrictedDFTSubspace {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (ha4 : N ≤ 4 * a + 2) :
    Module.finrank ℂ (restrictedDFTSubspace N a) = 4 * a + 2 - N := by
  set s := N - (2 * a + 1)
  have hs : s ≤ 2 * a + 1 := by omega
  let Φ : (Fin (2 * a + 1) → ℂ) →ₗ[ℂ] (Fin s → ℂ) := intervalToComplDFT N a
  have hker : LinearMap.ker Φ ≃ₗ[ℂ] restrictedDFTSubspace N a :=
    { toFun := fun u ↦ ⟨(intervalToSubspaceEquiv N a ha u.1 : ZMod N → ℂ),
        (intervalToComplDFT_eq_zero_iff ha u.1).mp u.2⟩
      invFun := fun f ↦ ⟨(intervalToSubspaceEquiv N a ha).symm ⟨f.1, f.2.1⟩,
        (intervalToComplDFT_eq_zero_iff ha _).mpr (by
          have h := (intervalToSubspaceEquiv N a ha).apply_symm_apply ⟨f.1, f.2.1⟩
          have hcoe : ((intervalToSubspaceEquiv N a ha)
              ((intervalToSubspaceEquiv N a ha).symm ⟨f.1, f.2.1⟩) : ZMod N → ℂ) = f.1 :=
            congrArg Subtype.val h
          rw [hcoe]
          exact f.2)⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c u ↦ Subtype.ext (by simp [map_smul])
      left_inv := fun u ↦ Subtype.ext ((intervalToSubspaceEquiv N a ha).symm_apply_apply u.1)
      right_inv := fun f ↦ by
        ext x
        exact congrFun (congrArg Subtype.val
          ((intervalToSubspaceEquiv N a ha).apply_symm_apply ⟨f.1, f.2.1⟩)) x }
  have hsurj : Function.Surjective Φ := by
    let M : Matrix (Fin s) (Fin s) ℂ :=
      Matrix.of fun r c : Fin s ↦
        ZMod.stdAddChar (-((intervalEmbed N a (Fin.castLE hs c)) * (complEmbed N a r)))
    have hdet : M.det ≠ 0 := by
      have hM : M = Matrix.of fun r c : Fin s ↦
          ZMod.stdAddChar (-((((a : ℤ) + 1 + (r : ℤ) : ℤ) : ZMod N) *
            ((-(a : ℤ) + (c : ℤ) : ℤ) : ZMod N))) := by
        ext r c
        simp only [M, Matrix.of_apply, intervalEmbed_apply, complEmbed, Fin.val_castLE]
        congr 2
        push_cast
        ring_nf
      rw [hM]
      exact det_dft_interval_submatrix_ne_zero (by omega : s ≤ N) ((a : ℤ) + 1) (-(a : ℤ))
    intro y
    let w : Fin s → ℂ := M⁻¹.mulVec y
    let u : Fin (2 * a + 1) → ℂ := fun c ↦
      if hc : c.1 < s then w ⟨c.1, hc⟩ else 0
    refine ⟨u, ?_⟩
    ext r
    have hrow : Φ u r = M.mulVec w r := by
      dsimp only [Φ, intervalToComplDFT, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        M, Matrix.of_apply, u]
      have hsum :
          ∑ c : Fin (2 * a + 1),
              ZMod.stdAddChar (-(intervalEmbed N a c * complEmbed N a r)) *
                (if hc : c.1 < s then w ⟨c.1, hc⟩ else 0) =
            ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * a + 1) ↦ c.1 < s),
              ZMod.stdAddChar (-(intervalEmbed N a c * complEmbed N a r)) *
                (if hc : c.1 < s then w ⟨c.1, hc⟩ else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [hc]
      rw [hsum]
      refine Finset.sum_bij
        (fun c (hc : c ∈ Finset.univ.filter (fun c : Fin (2 * a + 1) ↦ c.1 < s)) ↦
          (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : Fin s))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun c₁ _ c₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun c _ ↦ ⟨Fin.castLE hs c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun c hc ↦ ?_)
      have hlt : c.1 < s := (Finset.mem_filter.mp hc).2
      simp only [hlt, dite_true]
      rfl
    have hMw : M.mulVec w = y := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [hrow, hMw]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin, hker.finrank_eq] at hrk
  dsimp only [s] at hrk
  omega

/-- Proposition 2.1 (nontriviality criterion): for `0 ≤ a ≤ (N - 1) / 2`, `𝒞_a` is nontrivial if
and only if `a ≥ (N - 1) / 4` (`N ≤ 4 * a + 1`). -/
theorem restrictedDFTSubspace_nontrivial_iff {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) :
    Nontrivial (restrictedDFTSubspace N a) ↔ N ≤ 4 * a + 1 := by
  constructor
  · intro hnt
    by_contra hlt
    push Not at hlt
    set m := 2 * a + 1
    set s := N - m
    have hms : m ≤ s := by omega
    let M : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun r c : Fin m ↦
        ZMod.stdAddChar (-((intervalEmbed N a c) * (complEmbed N a (Fin.castLE hms r))))
    have hdet : M.det ≠ 0 := by
      have hM : M = Matrix.of fun r c : Fin m ↦
          ZMod.stdAddChar (-((((a : ℤ) + 1 + (r : ℤ) : ℤ) : ZMod N) *
            ((-(a : ℤ) + (c : ℤ) : ℤ) : ZMod N))) := by
        ext r c
        simp only [M, Matrix.of_apply, intervalEmbed_apply, complEmbed, Fin.val_castLE]
        congr 2
        push_cast
        ring_nf
      rw [hM]
      exact det_dft_interval_submatrix_ne_zero ha ((a : ℤ) + 1) (-(a : ℤ))
    obtain ⟨⟨f, hf⟩, hne⟩ := exists_ne (0 : restrictedDFTSubspace N a)
    apply hne
    ext x
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ discreteInterval N a
    · rw [← range_intervalEmbed] at hx
      obtain ⟨c, rfl⟩ := hx
      let v : Fin m → ℂ := fun c' ↦ f (intervalEmbed N a c')
      have hMv : M.mulVec v = 0 := by
        ext r
        have hcomp : complEmbed N a (Fin.castLE hms r) ∈ discreteIntervalCompl N a :=
          complEmbed_mem_compl ha (Fin.castLE hms r)
        have hhat0 : 𝓕 f (complEmbed N a (Fin.castLE hms r)) = 0 := hf.2 _ hcomp
        rw [ZMod.dft_apply] at hhat0
        have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha)
          (fun y ↦ ZMod.stdAddChar (-(y * complEmbed N a (Fin.castLE hms r))) • f y)
          (fun y hy ↦ by
            rw [range_intervalEmbed] at hy
            simp [hf.1 y hy])
        rw [hsum] at hhat0
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, v, Matrix.of_apply]
        exact hhat0
      have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
      exact congrFun hv0 c
    · exact hf.1 x hx
  · intro hle
    have hdim : 0 < Module.finrank ℂ (restrictedDFTSubspace N a) := by
      rw [finrank_restrictedDFTSubspace ha (by omega)]
      omega
    exact Module.finrank_pos_iff.mp hdim

end IntervalVandermonde

/-! ### Commutation of `J_0`, `J_1`, and `J` with `F_N` (Proposition 2.2) -/

section Commutation

/-- Spatial reflection `(R f)(x) = f(-x)` on `ZMod N → ℂ`. -/
def reflectOp (N : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x := f (-x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dft_comp_dft_eq_nsmul_reflectOp (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    𝓕 (𝓕 f) = (N : ℂ) • reflectOp N f := by
  ext x
  rw [ZMod.dft_dft]
  rfl

private lemma stdAddChar_add_neg_eq_two_cos (N : ℕ) [NeZero N] (k : ZMod N) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) =
      (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℂ) := by
  have hk_pos : k = Int.cast (k.val : ℤ) := by simp
  have hk_neg : (-k) = Int.cast (-(k.val : ℤ)) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs =>
    arg 1
    rw [hk_pos, ZMod.stdAddChar_coe]
  rw [hk_neg, ZMod.stdAddChar_coe, Complex.ofReal_cos, Complex.cos]
  push_cast
  have h1 :
      (2 : ℂ) * Real.pi * k.val / N * Complex.I =
        2 * Real.pi * Complex.I * k.val / N := by ring
  have h2 :
      -((2 : ℂ) * Real.pi * k.val / N) * Complex.I =
        2 * Real.pi * Complex.I * -(k.val : ℂ) / N := by ring
  rw [h1, h2]
  ring

/-- Proposition 2.2 (part 1): `J_0` commutes with `F_N`. -/
theorem j0Op_comm_dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    j0Op N (𝓕 f) = 𝓕 (j0Op N f) := by
  ext k
  have hshift1 : 𝓕 (fun x : ZMod N ↦ f (x + 1)) k = ZMod.stdAddChar k * 𝓕 f k := by
    have hfun : (fun x : ZMod N ↦ f (x + 1)) = ZMod.cyclicTranslate (-1 : ZMod N) f := by
      ext x
      simp [ZMod.cyclicTranslate_apply, sub_neg_eq_add]
    have harg : -((-1 : ZMod N) * k) = k := by ring
    rw [hfun, ZMod.dft_cyclicTranslate, harg, smul_eq_mul]
  have hshift2 : 𝓕 (fun x : ZMod N ↦ f (x - 1)) k = ZMod.stdAddChar (-k) * 𝓕 f k := by
    have hfun : (fun x : ZMod N ↦ f (x - 1)) = ZMod.cyclicTranslate (1 : ZMod N) f := by
      ext x
      simp [ZMod.cyclicTranslate_apply]
    rw [hfun, ZMod.dft_cyclicTranslate, one_mul, smul_eq_mul]
  have hdiag :
      𝓕 (fun x : ZMod N ↦ (j0DiagCoeff N x : ℂ) * f x) k = 𝓕 f (k + 1) + 𝓕 f (k - 1) := by
    have hmul :
        (fun x : ZMod N ↦ (j0DiagCoeff N x : ℂ) * f x) =
          ZMod.freqModulate (1 : ZMod N) f + ZMod.freqModulate (-1 : ZMod N) f := by
      ext x
      simp only [Pi.add_apply, ZMod.freqModulate_apply, smul_eq_mul, one_mul, neg_one_mul,
        j0DiagCoeff_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [← add_mul, stdAddChar_add_neg_eq_two_cos]
    rw [hmul, map_add, Pi.add_apply, ZMod.dft_freqModulate, ZMod.dft_freqModulate,
      ZMod.cyclicTranslate_apply, ZMod.cyclicTranslate_apply, sub_neg_eq_add]
    ring
  have hdecomp :
      j0Op N f =
        (fun x ↦ f (x + 1)) + (fun x ↦ (j0DiagCoeff N x : ℂ) * f x) + (fun x ↦ f (x - 1)) := by
    ext x
    rfl
  rw [hdecomp, map_add, map_add, Pi.add_apply, Pi.add_apply, hshift1, hdiag, hshift2]
  simp only [j0Op_apply, j0DiagCoeff_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← stdAddChar_add_neg_eq_two_cos]
  ring

lemma zmod_val_eq_add_mul (N : ℕ) [NeZero N] (n : ℤ) :
    ∃ q : ℤ, (((Int.cast n : ZMod N).val : ℕ) : ℤ) = n + (N : ℤ) * q := by
  have hcast : (Int.cast (((Int.cast n : ZMod N).val : ℕ) : ℤ) : ZMod N) = Int.cast n := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  obtain ⟨q, hq⟩ := hcast
  exact ⟨-q, by linarith⟩

private lemma j1OffDiagCoeff_cast_eq (N : ℕ) [NeZero N] (n : ℤ) :
    (j1OffDiagCoeff N (Int.cast n) : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) - 1) / (N : ℂ)) +
          Complex.exp (-(Real.pi * Complex.I * (2 * (n : ℂ) - 1) / (N : ℂ)))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [j1OffDiagCoeff_apply]
  obtain ⟨q, hq⟩ := zmod_val_eq_add_mul N n
  have hqR : (((Int.cast n : ZMod N).val : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  rw [hqR]
  have harg :
      Real.pi * (2 * ((n : ℝ) + (N : ℝ) * (q : ℝ)) - 1) / (N : ℝ) =
        Real.pi * (2 * (n : ℝ) - 1) / (N : ℝ) + (q : ℤ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, Real.cos_add_int_mul_two_pi, Complex.ofReal_cos, Complex.cos]
  push_cast
  have h1 :
      (Real.pi : ℂ) * (2 * (n : ℂ) - 1) / (N : ℂ) * Complex.I =
        Real.pi * Complex.I * (2 * (n : ℂ) - 1) / (N : ℂ) := by ring
  have h2 :
      -((Real.pi : ℂ) * (2 * (n : ℂ) - 1) / (N : ℂ)) * Complex.I =
        -(Real.pi * Complex.I * (2 * (n : ℂ) - 1) / (N : ℂ)) := by ring
  rw [h1, h2]
  ring

private lemma stdAddChar_neg_intCast (N : ℕ) [NeZero N] (a b : ℤ) :
    ZMod.stdAddChar (-((Int.cast a : ZMod N) * Int.cast b)) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (N : ℂ)) := by
  rw [← Int.cast_mul, ← Int.cast_neg, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

private lemma j1Op_comm_dft_summand (N : ℕ) [NeZero N] (j k : ZMod N) :
    (j1OffDiagCoeff N (k + 1) : ℂ) * ZMod.stdAddChar (-(j * (k + 1))) +
      (j1OffDiagCoeff N k : ℂ) * ZMod.stdAddChar (-(j * (k - 1))) =
    ZMod.stdAddChar (-((j - 1) * k)) * (j1OffDiagCoeff N j : ℂ) +
      ZMod.stdAddChar (-((j + 1) * k)) * (j1OffDiagCoeff N (j + 1) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hk_eq : k = (Int.cast (k.val : ℤ) : ZMod N) := by simp
  have hj_eq : j = (Int.cast (j.val : ℤ) : ZMod N) := by simp
  have hk1 : k + 1 = (Int.cast ((k.val : ℤ) + 1) : ZMod N) := by push_cast; simp
  have hk_sub : k - 1 = (Int.cast ((k.val : ℤ) - 1) : ZMod N) := by push_cast; simp
  have hj1 : j + 1 = (Int.cast ((j.val : ℤ) + 1) : ZMod N) := by push_cast; simp
  have hj_sub : j - 1 = (Int.cast ((j.val : ℤ) - 1) : ZMod N) := by push_cast; simp
  have ha_k1 : (j1OffDiagCoeff N (k + 1) : ℂ) =
      (j1OffDiagCoeff N (Int.cast ((k.val : ℤ) + 1)) : ℂ) := by rw [hk1]
  have ha_k : (j1OffDiagCoeff N k : ℂ) =
      (j1OffDiagCoeff N (Int.cast (k.val : ℤ)) : ℂ) :=
    congrArg (fun x : ZMod N ↦ (j1OffDiagCoeff N x : ℂ)) hk_eq
  have ha_j : (j1OffDiagCoeff N j : ℂ) =
      (j1OffDiagCoeff N (Int.cast (j.val : ℤ)) : ℂ) :=
    congrArg (fun x : ZMod N ↦ (j1OffDiagCoeff N x : ℂ)) hj_eq
  have ha_j1 : (j1OffDiagCoeff N (j + 1) : ℂ) =
      (j1OffDiagCoeff N (Int.cast ((j.val : ℤ) + 1)) : ℂ) := by rw [hj1]
  have h_e1 : ZMod.stdAddChar (-(j * (k + 1))) =
      Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * ((k.val : ℂ) + 1) / (N : ℂ)) := by
    rw [hk1]
    have h1 : -(j * Int.cast ((k.val : ℤ) + 1)) =
        -((Int.cast (j.val : ℤ) : ZMod N) * Int.cast ((k.val : ℤ) + 1)) := by
      rw [← hj_eq]
    rw [h1, stdAddChar_neg_intCast]
    push_cast
    rfl
  have h_e2 : ZMod.stdAddChar (-(j * (k - 1))) =
      Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * ((k.val : ℂ) - 1) / (N : ℂ)) := by
    rw [hk_sub]
    have h1 : -(j * Int.cast ((k.val : ℤ) - 1)) =
        -((Int.cast (j.val : ℤ) : ZMod N) * Int.cast ((k.val : ℤ) - 1)) := by
      rw [← hj_eq]
    rw [h1, stdAddChar_neg_intCast]
    push_cast
    rfl
  have h_e3 : ZMod.stdAddChar (-((j - 1) * k)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((j.val : ℂ) - 1) * (k.val : ℂ) / (N : ℂ)) := by
    rw [hj_sub]
    have h1 : -(Int.cast ((j.val : ℤ) - 1) * k) =
        -((Int.cast ((j.val : ℤ) - 1) : ZMod N) * Int.cast (k.val : ℤ)) := by
      rw [← hk_eq]
    rw [h1, stdAddChar_neg_intCast]
    push_cast
    rfl
  have h_e4 : ZMod.stdAddChar (-((j + 1) * k)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((j.val : ℂ) + 1) * (k.val : ℂ) / (N : ℂ)) := by
    rw [hj1]
    have h1 : -(Int.cast ((j.val : ℤ) + 1) * k) =
        -((Int.cast ((j.val : ℤ) + 1) : ZMod N) * Int.cast (k.val : ℤ)) := by
      rw [← hk_eq]
    rw [h1, stdAddChar_neg_intCast]
    push_cast
    rfl
  rw [ha_k1, ha_k, ha_j, ha_j1, j1OffDiagCoeff_cast_eq, j1OffDiagCoeff_cast_eq,
    j1OffDiagCoeff_cast_eq, j1OffDiagCoeff_cast_eq, h_e1, h_e2, h_e3, h_e4]
  push_cast
  simp only [add_mul, mul_add, mul_sub]
  have hL : ∀ a b : ℂ, (1 / 2 : ℂ) * a * b = (1 / 2 : ℂ) * (a * b) := fun _ _ ↦ by ring
  have hR : ∀ a b : ℂ, a * ((1 / 2 : ℂ) * b) = (1 / 2 : ℂ) * (a * b) := fun _ _ ↦ by ring
  simp only [hL, hR, ← Complex.exp_add]
  have exp_eq {z w : ℂ} (h : z = w) : Complex.exp z = Complex.exp w := congrArg Complex.exp h
  have ha :
      Complex.exp ((Real.pi * Complex.I * (2 * (k.val : ℂ)) +
          Real.pi * Complex.I * (2 * 1) - Real.pi * Complex.I * 1) / (N : ℂ) +
        (-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) +
          -2 * Real.pi * Complex.I * (j.val : ℂ) * 1) / (N : ℂ)) =
      Complex.exp ((-2 * Real.pi * Complex.I * (j.val : ℂ) -
          -2 * Real.pi * Complex.I * 1) * (k.val : ℂ) / (N : ℂ) +
        -((Real.pi * Complex.I * (2 * (j.val : ℂ)) - Real.pi * Complex.I * 1) / (N : ℂ))) :=
    exp_eq (by field_simp; ring)
  have hb :
      Complex.exp (-((Real.pi * Complex.I * (2 * (k.val : ℂ)) +
          Real.pi * Complex.I * (2 * 1) - Real.pi * Complex.I * 1) / (N : ℂ)) +
        (-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) +
          -2 * Real.pi * Complex.I * (j.val : ℂ) * 1) / (N : ℂ)) =
      Complex.exp ((-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) +
          -2 * Real.pi * Complex.I * 1 * (k.val : ℂ)) / (N : ℂ) +
        -((Real.pi * Complex.I * (2 * (j.val : ℂ)) +
          Real.pi * Complex.I * (2 * 1) - Real.pi * Complex.I * 1) / (N : ℂ))) :=
    exp_eq (by field_simp; ring)
  have hc :
      Complex.exp ((Real.pi * Complex.I * (2 * (k.val : ℂ)) - Real.pi * Complex.I * 1) / (N : ℂ) +
        (-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) -
          -2 * Real.pi * Complex.I * (j.val : ℂ) * 1) / (N : ℂ)) =
      Complex.exp ((-2 * Real.pi * Complex.I * (j.val : ℂ) -
          -2 * Real.pi * Complex.I * 1) * (k.val : ℂ) / (N : ℂ) +
        (Real.pi * Complex.I * (2 * (j.val : ℂ)) - Real.pi * Complex.I * 1) / (N : ℂ)) :=
    exp_eq (by field_simp; ring)
  have hd :
      Complex.exp (-((Real.pi * Complex.I * (2 * (k.val : ℂ)) -
          Real.pi * Complex.I * 1) / (N : ℂ)) +
        (-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) -
          -2 * Real.pi * Complex.I * (j.val : ℂ) * 1) / (N : ℂ)) =
      Complex.exp ((-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) +
          -2 * Real.pi * Complex.I * 1 * (k.val : ℂ)) / (N : ℂ) +
        (Real.pi * Complex.I * (2 * (j.val : ℂ)) +
          Real.pi * Complex.I * (2 * 1) - Real.pi * Complex.I * 1) / (N : ℂ)) :=
    exp_eq (by field_simp; ring)
  rw [ha, hb, hc, hd]
  ring

/-- Proposition 2.2 (part 2): `J_1` commutes with `F_N`. -/
theorem j1Op_comm_dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    j1Op N (𝓕 f) = 𝓕 (j1Op N f) := by
  ext k
  simp only [j1Op_apply, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]
  have h1 :
      ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * ((j1OffDiagCoeff N (x + 1) : ℂ) * f (x + 1)) =
        ∑ j : ZMod N,
          ZMod.stdAddChar (-((j - 1) * k)) * ((j1OffDiagCoeff N j : ℂ) * f j) := by
    refine Finset.sum_bij (fun x (_ : x ∈ Finset.univ) ↦ x + 1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun j _ ↦ ⟨j - 1, Finset.mem_univ _, sub_add_cancel j 1⟩)
      (fun x _ ↦ ?_)
    rw [add_sub_cancel_right]
  have h2 :
      ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * ((j1OffDiagCoeff N x : ℂ) * f (x - 1)) =
        ∑ j : ZMod N,
          ZMod.stdAddChar (-((j + 1) * k)) * ((j1OffDiagCoeff N (j + 1) : ℂ) * f j) := by
    refine Finset.sum_bij (fun x (_ : x ∈ Finset.univ) ↦ x - 1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun j _ ↦ ⟨j + 1, Finset.mem_univ _, add_sub_cancel_right j 1⟩)
      (fun x _ ↦ ?_)
    rw [sub_add_cancel]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_
  have hs := congrArg (· * f j) (j1Op_comm_dft_summand N j k)
  simpa only [add_mul, mul_assoc, mul_add] using hs

/-- Proposition 2.2: `J = J_1 - cos(π(2a+1)/N) J_0` commutes with `F_N`. -/
theorem jOp_comm_dft (N a : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    jOp N a (𝓕 f) = 𝓕 (jOp N a f) := by
  funext x
  have h1 := congrFun (j1Op_comm_dft N f) x
  have h0 := congrFun (j0Op_comm_dft N f) x
  change j1Op N (𝓕 f) x -
      (Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) : ℂ) * j0Op N (𝓕 f) x =
    𝓕 (jOp N a f) x
  rw [h1, h0]
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = ZMod.stdAddChar (-(k * x)) *
    (j1Op N f k - (Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) : ℂ) * j0Op N f k)
  ring

/-- `J` commutes with spatial reflection `(R f)(x) = f(-x)`. -/
theorem jOp_comm_reflectOp (N a : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    jOp N a (reflectOp N f) = reflectOp N (jOp N a f) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext x
  have h1 := congrFun (jOp_comm_dft N a (𝓕 f)) x
  rw [jOp_comm_dft N a f, dft_comp_dft_eq_nsmul_reflectOp, dft_comp_dft_eq_nsmul_reflectOp,
    map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  exact mul_left_cancel₀ hN h1

end Commutation

end Papers.arxiv_2407_20379
