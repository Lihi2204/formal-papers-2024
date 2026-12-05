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

public import Papers.arxiv_2407_20379.ExtremalBasis
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Low-Dimensional Explicit Eigenbases and Eigenvalue Multiplicities of `F_N|_{𝒞_a}`

Formalization of Proposition 2.6 / Spectral Theorem (f) (Figure 1 eigenvalue multiplicity table)
and Section 5 (Cases 1–4 explicit eigenfunctions of `F_N` on `𝒞_m` for `1 ≤ dim 𝒞_m ≤ 4`) of
W. Riley Casper and Milen Yakimov, *The restricted Discrete Fourier Transform* (`arXiv:2407.20379`),
proved under standard Lean axioms: twisted shift operator `J_0^{(λ)}` (`twistedShiftOp`,
`dft_twistedShiftOp`, `twistedShiftOp_mem_restrictedDFTSubspace`, `twistedShiftOp_apply_succ`),
Cases 1–4 explicit eigenfunctions (`case1_eigenfunc`, `case2EvenFunc`, `case2OddFunc`,
`case3OddFunc`, `case3EvenFuncPlus`, `case3EvenFuncMinus`, `case4EvenFuncPlus`,
`case4EvenFuncMinus`, `case4OddFuncPlus`, `case4OddFuncMinus`), and Figure 1 eigenvalue
multiplicities (`restrictedDFT_eigenspace_finrank`, `restrictedDFT_figure1_multiplicities`).
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

/-! ### The Twisted Shift Operator `J_0^{(λ)}` (Proposition 2.6) -/

section TwistedShift

/-- The twisted shift operator
`J_0^{(λ)} := δ_x + λ⁻¹ F_N⁻¹ δ_x F_N + λ⁻² F_N⁻² δ_x F_N² + λ⁻³ F_N⁻³ δ_x F_N³`
on `ZMod N → ℂ`. -/
noncomputable def twistedShiftOp (N : ℕ) [NeZero N] (lam : ℂ) :
    (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x :=
    f (x + 1) + lam⁻¹ * ZMod.stdAddChar (-x) * f x +
      lam⁻¹ ^ 2 * f (x - 1) + lam⁻¹ ^ 3 * ZMod.stdAddChar x * f x
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem twistedShiftOp_apply {N : ℕ} [NeZero N] (lam : ℂ) (f : ZMod N → ℂ) (x : ZMod N) :
    twistedShiftOp N lam f x =
      f (x + 1) + lam⁻¹ * ZMod.stdAddChar (-x) * f x +
        lam⁻¹ ^ 2 * f (x - 1) + lam⁻¹ ^ 3 * ZMod.stdAddChar x * f x :=
  rfl

/-- Twisted commutation relation `𝓕 (J_0^{(λ)} f) = λ⁻¹ • J_0^{(λ)} (𝓕 f)` when `λ^4 = 1`. -/
theorem dft_twistedShiftOp {N : ℕ} [NeZero N] {lam : ℂ} (hlam : lam ^ 4 = 1) (f : ZMod N → ℂ) :
    𝓕 (twistedShiftOp N lam f) = lam⁻¹ • twistedShiftOp N lam (𝓕 f) := by
  have hinv4 : lam⁻¹ ^ 4 = 1 := by rw [inv_pow, hlam, inv_one]
  ext k
  have hshift1 : 𝓕 (fun x : ZMod N ↦ f (x + 1)) k = ZMod.stdAddChar k * 𝓕 f k := by
    rw [show (fun x : ZMod N ↦ f (x + 1)) = ZMod.cyclicTranslate (-1 : ZMod N) f by
      ext x; simp [ZMod.cyclicTranslate_apply, sub_neg_eq_add], ZMod.dft_cyclicTranslate]
    simp [smul_eq_mul]
  have hshift2 : 𝓕 (fun x : ZMod N ↦ f (x - 1)) k = ZMod.stdAddChar (-k) * 𝓕 f k := by
    rw [show (fun x : ZMod N ↦ f (x - 1)) = ZMod.cyclicTranslate (1 : ZMod N) f by
      ext x; simp [ZMod.cyclicTranslate_apply], ZMod.dft_cyclicTranslate, one_mul, smul_eq_mul]
  have hmod1 : 𝓕 (fun x : ZMod N ↦ ZMod.stdAddChar (-x) * f x) k = 𝓕 f (k + 1) := by
    rw [show (fun x : ZMod N ↦ ZMod.stdAddChar (-x) * f x) = ZMod.freqModulate (-1 : ZMod N) f by
      ext x; simp [ZMod.freqModulate_apply, smul_eq_mul],
      ZMod.dft_freqModulate, ZMod.cyclicTranslate_apply, sub_neg_eq_add]
  have hmod2 : 𝓕 (fun x : ZMod N ↦ ZMod.stdAddChar x * f x) k = 𝓕 f (k - 1) := by
    rw [show (fun x : ZMod N ↦ ZMod.stdAddChar x * f x) = ZMod.freqModulate (1 : ZMod N) f by
      ext x; simp [ZMod.freqModulate_apply, smul_eq_mul],
      ZMod.dft_freqModulate, ZMod.cyclicTranslate_apply]
  have hdecomp : twistedShiftOp N lam f = (fun x ↦ f (x + 1)) +
      lam⁻¹ • (fun x ↦ ZMod.stdAddChar (-x) * f x) + (lam⁻¹ ^ 2) • (fun x ↦ f (x - 1)) +
      (lam⁻¹ ^ 3) • (fun x ↦ ZMod.stdAddChar x * f x) := by
    ext x; simp only [twistedShiftOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hshift1, hmod1, hshift2, hmod2,
    twistedShiftOp_apply]
  linear_combination (ZMod.stdAddChar k * 𝓕 f k) * hinv4.symm

theorem discreteInterval_mono {N a b : ℕ} (hab : a ≤ b) :
    discreteInterval N a ⊆ discreteInterval N b := by
  rintro x ⟨k, hlo, hhi, rfl⟩; exact ⟨k, by omega, by omega, rfl⟩

theorem restrictedDFTSubspace_mono {N a b : ℕ} [NeZero N] (hab : a ≤ b) :
    restrictedDFTSubspace N a ≤ restrictedDFTSubspace N b := fun _ hf ↦
  ⟨fun x hx ↦ hf.1 x fun hxa ↦ hx (discreteInterval_mono hab hxa),
   fun x hx ↦ hf.2 x fun hxa ↦ hx (discreteInterval_mono hab hxa)⟩

theorem twistedShiftOp_mem_supportSubspace {N a : ℕ} [NeZero N] (lam : ℂ) {g : ZMod N → ℂ}
    (hg : g ∈ supportSubspace N (discreteInterval N a)) :
    twistedShiftOp N lam g ∈ supportSubspace N (discreteInterval N (a + 1)) := by
  intro x hx
  have hx0 : x ∉ discreteInterval N a := fun h ↦ hx (discreteInterval_mono (Nat.le_succ a) h)
  have hx_add : x + 1 ∉ discreteInterval N a := by
    rintro ⟨k, hlo, hhi, hxk⟩; apply hx; refine ⟨k - 1, by omega, by omega, ?_⟩
    rw [eq_sub_of_add_eq hxk]; push_cast; ring
  have hx_sub : x - 1 ∉ discreteInterval N a := by
    rintro ⟨k, hlo, hhi, hxk⟩; apply hx; refine ⟨k + 1, by omega, by omega, ?_⟩
    rw [sub_eq_iff_eq_add.mp hxk]; push_cast; ring
  simp [twistedShiftOp_apply, hg x hx0, hg (x + 1) hx_add, hg (x - 1) hx_sub]

/-- `J_0^{(λ)}` maps `𝒞_a` into `𝒞_{a+1}` whenever `λ^4 = 1`. -/
theorem twistedShiftOp_mem_restrictedDFTSubspace {N a : ℕ} [NeZero N] {lam : ℂ}
    (hlam : lam ^ 4 = 1) {f : ZMod N → ℂ} (hf : f ∈ restrictedDFTSubspace N a) :
    twistedShiftOp N lam f ∈ restrictedDFTSubspace N (a + 1) :=
  ⟨twistedShiftOp_mem_supportSubspace lam hf.1, by
    change 𝓕 (twistedShiftOp N lam f) ∈ supportSubspace N (discreteInterval N (a + 1))
    rw [dft_twistedShiftOp hlam]
    exact Submodule.smul_mem _ _ (twistedShiftOp_mem_supportSubspace lam hf.2)⟩

private lemma intCast_notMem_discreteInterval_of_gt {N a : ℕ} (ha : 2 * a + 3 ≤ N)
    {j : ℤ} (hj_lo : (a : ℤ) < j) (hj_hi : j ≤ (a : ℤ) + 2) :
    (j : ZMod N) ∉ discreteInterval N a := by
  rintro ⟨k, hlo, hhi, hcast⟩
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have hdiff : ((N : ℤ)) ∣ (j - k) := by
    rw [show j - k = -(k - j) by ring]; exact dvd_neg.mpr hcast
  have heq := Int.eq_zero_of_abs_lt_dvd hdiff (abs_lt.mpr ⟨by omega, by omega⟩); omega

/-- At `x = a + 1`, `(J_0^{(λ)} f)(a + 1) = λ⁻² f(a)` for `f ∈ L²([-a, a])` when `2a + 3 ≤ N`. -/
theorem twistedShiftOp_apply_succ {N a : ℕ} [NeZero N] (ha : 2 * a + 3 ≤ N) (lam : ℂ)
    {f : ZMod N → ℂ} (hf : f ∈ supportSubspace N (discreteInterval N a)) :
    twistedShiftOp N lam f ((a + 1 : ℕ) : ZMod N) = lam⁻¹ ^ 2 * f (a : ZMod N) := by
  have h0 : f ((a + 1 : ℕ) : ZMod N) = 0 := by
    rw [show ((a + 1 : ℕ) : ZMod N) = (((a : ℤ) + 1 : ℤ) : ZMod N) by push_cast; ring]
    exact hf _ (intCast_notMem_discreteInterval_of_gt ha (by omega) (by omega))
  have h2 : f (((a + 1 : ℕ) : ZMod N) + 1) = 0 := by
    rw [show ((a + 1 : ℕ) : ZMod N) + 1 = (((a : ℤ) + 2 : ℤ) : ZMod N) by push_cast; ring]
    exact hf _ (intCast_notMem_discreteInterval_of_gt ha (by omega) (by omega))
  rw [twistedShiftOp_apply, h0, h2,
    show ((a + 1 : ℕ) : ZMod N) - 1 = (a : ZMod N) by push_cast; ring]; ring

end TwistedShift

/-! ### Reflection Symmetry and Boundary Evaluation on `𝒞_m` -/

section ReflectionAndBoundary

@[simp]
private lemma reflectOp_apply_eq (N : ℕ) (f : ZMod N → ℂ) (x : ZMod N) :
    reflectOp N f x = f (-x) :=
  rfl

@[simp]
private lemma extremalBasisVec_apply_eq (N a k : ℕ) [NeZero N] (x : ZMod N) :
    extremalBasisVec N a k x = ZMod.stdAddChar (-((k : ZMod N) * x)) * psiFunc N a x :=
  rfl

@[simp]
private lemma extremalBasisVec_zero_eq (N m : ℕ) [NeZero N] :
    extremalBasisVec N m 0 = psiFunc N m := by
  ext x; simp [extremalBasisVec_apply_eq]

theorem dft_reflectOp (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    𝓕 (reflectOp N f) = reflectOp N (𝓕 f) := by
  ext k; simp only [ZMod.dft_apply, reflectOp_apply_eq]
  refine Equiv.sum_comp (Equiv.neg (ZMod N)) _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.neg_apply, neg_neg, smul_eq_mul]; congr 2; ring

private lemma dft_dft_of_even {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (heven : ∀ x, f (-x) = f x) :
    𝓕 (𝓕 f) = (N : ℂ) • f := by
  rw [dft_comp_dft_eq_nsmul_reflectOp]; congr 1; ext x; exact heven x

private lemma dft_dft_of_odd {N : ℕ} [NeZero N] {f : ZMod N → ℂ} (hodd : ∀ x, f (-x) = -f x) :
    𝓕 (𝓕 f) = -(N : ℂ) • f := by
  rw [dft_comp_dft_eq_nsmul_reflectOp]
  ext x; simp only [Pi.smul_apply, smul_eq_mul, reflectOp_apply_eq, hodd x]; ring

/-- Reflection identity `ψ_m(-x) = ξ^{-(d-1)x} ψ_m(x)` when `N = 4m + 2 - d` with `1 ≤ d ≤ 4`. -/
theorem psiFunc_neg_of_four_sub {N m d : ℕ} [NeZero N] (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hN : N = 4 * m + 2 - d) (hm : 2 * m + 1 ≤ N) (x : ZMod N) :
    psiFunc N m (-x) = ZMod.stdAddChar (-(((d - 1 : ℕ) : ZMod N) * x)) * psiFunc N m x := by
  by_cases hx : x ∈ discreteInterval N m
  · obtain ⟨j, hj_lo, hj_hi, rfl⟩ := hx
    have hcast_neg : (-(j : ZMod N)) = ((-j : ℤ) : ZMod N) := by push_cast; ring
    rw [hcast_neg, psiFunc_intCast hm (by omega) (by omega), psiFunc_intCast hm hj_lo hj_hi]
    set s := N - 2 * m - 1
    have hN_pos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hprod_eq :
        (∏ k ∈ Finset.Icc 1 s,
          (Real.sin (Real.pi * ((m : ℝ) + (k : ℝ) - ((-j : ℤ) : ℝ)) / (N : ℝ)) : ℂ)) =
        ∏ k ∈ Finset.Icc 1 s,
          (Real.sin (Real.pi * ((m : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) := by
      refine Finset.prod_bij (fun k _ ↦ s + 1 - k)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun k hk ↦ ⟨s + 1 - k, by rw [Finset.mem_Icc] at hk ⊢; omega,
          by rw [Finset.mem_Icc] at hk; omega⟩) (fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      have harg : Real.pi * ((m : ℝ) + (k : ℝ) - ((-j : ℤ) : ℝ)) / (N : ℝ) =
          Real.pi - Real.pi * ((m : ℝ) + ((s + 1 - k : ℕ) : ℝ) - (j : ℝ)) / (N : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ s + 1)]
        have hsR : (s : ℝ) = 2 * (m : ℝ) + 1 - (d : ℝ) := by
          exact_mod_cast (show (s : ℤ) = 2 * (m : ℤ) + 1 - (d : ℤ) by dsimp [s]; omega)
        have hNR : (N : ℝ) = 4 * (m : ℝ) + 2 - (d : ℝ) := by
          exact_mod_cast (show (N : ℤ) = 4 * (m : ℤ) + 2 - (d : ℤ) by omega)
        push_cast; field_simp [hN_pos]; linarith
      rw [harg, Real.sin_pi_sub]
    rw [hprod_eq, ← mul_assoc]; congr 1
    have hd_sub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hchar : ZMod.stdAddChar (-(((d - 1 : ℕ) : ZMod N) * (j : ZMod N))) =
        ZMod.stdAddChar (((-((d : ℤ) - 1) * j : ℤ) : ZMod N)) := by
      congr 1; rw [← Int.cast_natCast, hd_sub]; push_cast; ring
    rw [hchar, ZMod.stdAddChar_coe, ← Complex.exp_add]; congr 1
    have h4m : 4 * (m : ℂ) + 2 - (N : ℂ) - 1 = (d : ℂ) - 1 := by
      exact_mod_cast (show (4 * (m : ℤ) + 2 - (N : ℤ) - 1 : ℤ) = (d : ℤ) - 1 by omega)
    push_cast; rw [h4m]; field_simp [hNC_ne]; ring
  · simp [psiFunc_apply_of_notMem hx,
      psiFunc_apply_of_notMem (mt neg_mem_discreteInterval_iff.mp hx)]

/-- `ψ_m(m) ≠ 0` whenever `2m + 1 ≤ N`. -/
theorem psiFunc_at_self_ne_zero {N m : ℕ} (hm : 2 * m + 1 ≤ N) :
    psiFunc N m (m : ZMod N) ≠ 0 := by
  rw [← Function.mem_support, psiFunc_support_eq hm]
  exact ⟨(m : ℤ), by omega, by omega, by simp⟩

/-- Exact positive real evaluation `(𝓕 ψ_m)(m) = N · 2^{-(N - 2m - 1)}` when `2m + 1 ≤ N`. -/
theorem dft_psiFunc_at_self {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N) :
    𝓕 (psiFunc N m) (m : ZMod N) = (N : ℂ) * (1 / 2 : ℂ) ^ (N - 2 * m - 1) := by
  rw [← extremalBasisVec_zero_eq, dft_extremalBasisVec_eq hm 0 (m : ZMod N)]; dsimp only
  rw [show ((((m : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ZMod N) - (m : ZMod N)) = 0 by simp]; simp

/-- For `1 ≤ k < 4m + 2 - N`, `(𝓕 (ξ^{-kx} ψ_m))(m) = 0`. -/
theorem dft_extremalBasisVec_at_self_of_pos {N m k : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hk1 : 1 ≤ k) (hkr : k < 4 * m + 2 - N) :
    𝓕 (extremalBasisVec N m k) (m : ZMod N) = 0 := by
  by_contra hne
  change 𝓕 (extremalBasisVec N m k) (m : ZMod N) ≠ 0 at hne
  rw [← Function.mem_support, support_dft_extremalBasisVec hm k] at hne
  obtain ⟨j, hj_lo, hj_hi, hcast⟩ := hne
  rw [show ((m : ZMod N)) = ((m : ℤ) : ZMod N) by simp,
    ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have heq := Int.eq_zero_of_abs_lt_dvd hcast (abs_lt.mpr ⟨by omega, by omega⟩); omega

/-- Reflection action on the extremal basis: `R (e_k) = e_{d - 1 - k}` for `k < d`
when `N = 4m + 2 - d` (`1 ≤ d ≤ 4`). -/
theorem reflectOp_extremalBasisVec {N m d k : ℕ} [NeZero N] (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hN : N = 4 * m + 2 - d) (hm : 2 * m + 1 ≤ N) (hk : k < d) :
    reflectOp N (extremalBasisVec N m k) = extremalBasisVec N m (d - 1 - k) := by
  ext x; simp only [reflectOp_apply_eq, extremalBasisVec_apply_eq,
    psiFunc_neg_of_four_sub hd1 hd4 hN hm x]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2
  rw [Nat.cast_sub (by omega : k ≤ d - 1)]; ring

/-- Expansion of any element of `𝒞_m` in the extremal basis when `N = 4m + 2 - d`. -/
theorem mem_restrictedDFTSubspace_repr_sum {N m d : ℕ} [NeZero N] (hd1 : 1 ≤ d)
    (hN : N = 4 * m + 2 - d) (hm : 2 * m + 1 ≤ N) {g : ZMod N → ℂ}
    (hg : g ∈ restrictedDFTSubspace N m) :
    ∃ c : Fin d → ℂ, g = ∑ k : Fin d, c k • extremalBasisVec N m k.1 := by
  have hr : 4 * m + 2 - N = d := by omega
  let b := extremalBasis N m hm (by omega : 0 < 4 * m + 2 - N)
  let e : Fin d ≃ Fin (4 * m + 2 - N) := finCongr hr.symm
  refine ⟨fun k ↦ b.repr ⟨g, hg⟩ (e k), ?_⟩
  have hval : (⟨g, hg⟩ : restrictedDFTSubspace N m).1 =
      (∑ i : Fin (4 * m + 2 - N), b.repr ⟨g, hg⟩ i • b i).1 :=
    congrArg Subtype.val (b.sum_repr ⟨g, hg⟩).symm
  rw [Submodule.coe_sum] at hval; refine hval.trans ((Equiv.sum_comp e _).symm.trans ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Submodule.coe_smul, extremalBasis_apply]; rfl

/-- Uniqueness of extremal basis coordinates on `𝒞_m`. -/
theorem extremalBasisVec_coords_inj {N m d : ℕ} [NeZero N] (hd1 : 1 ≤ d)
    (hN : N = 4 * m + 2 - d) (hm : 2 * m + 1 ≤ N) {c₁ c₂ : Fin d → ℂ}
    (h : (∑ k : Fin d, c₁ k • extremalBasisVec N m k.1) =
      ∑ k : Fin d, c₂ k • extremalBasisVec N m k.1) :
    c₁ = c₂ := by
  have hr : 4 * m + 2 - N = d := by omega
  let e : Fin (4 * m + 2 - N) ≃ Fin d := finCongr hr
  have hli := Fintype.linearIndependent_iff.mp
    (extremalBasisVec_linearIndependent hm (by omega : 0 < 4 * m + 2 - N))
  have hs : ∀ f : Fin d → ℂ, (∑ i : Fin (4 * m + 2 - N), f (e i) • extremalBasisVec N m i.1) =
      ∑ k : Fin d, f k • extremalBasisVec N m k.1 := fun f ↦
    (Equiv.sum_comp e (fun k ↦ f k • extremalBasisVec N m k.1)).trans
      (Finset.sum_congr rfl fun i _ ↦ by simp)
  have h0 : ∑ i : Fin (4 * m + 2 - N), (c₁ (e i) - c₂ (e i)) • extremalBasisVec N m i.1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hs, h, sub_self]
  ext k; simpa using sub_eq_zero.mp (hli (fun i ↦ c₁ (e i) - c₂ (e i)) h0 (e.symm k))

end ReflectionAndBoundary

/-! ### Explicit Eigenfunctions on `𝒞_m` for Dimensions 1, 2, 3, and 4 (Section 5) -/

section LowDimEigenfunctions

private lemma prod_sin_pos_real {N m s : ℕ} (hN : 0 < N) (hs : m + s < N) :
    ∃ P : ℝ, 0 < P ∧
      (∏ k ∈ Finset.Icc 1 s,
        (Real.sin (Real.pi * ((m : ℝ) + (k : ℝ) - (m : ℝ)) / (N : ℝ)) : ℂ)) = (P : ℂ) := by
  refine ⟨∏ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) / (N : ℝ)),
    Finset.prod_pos fun k hk ↦ ?_,
    by rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun k _ ↦ by congr 2; ring⟩
  rw [Finset.mem_Icc] at hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hk_pos) hN_pos)
    ((div_lt_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos]))

private lemma psiFunc_at_m_exp {N m d : ℕ} (hd1 : 1 ≤ d) (hN : N = 4 * m + 2 - d)
    (hm : 2 * m + 1 ≤ N) :
    ∃ P : ℝ, 0 < P ∧
      psiFunc N m (m : ZMod N) =
        Complex.exp (Real.pi * Complex.I * ((d : ℂ) - 1) * (m : ℂ) / (N : ℂ)) * (P : ℂ) := by
  obtain ⟨P, hP_pos, hP_eq⟩ := prod_sin_pos_real (N := N) (m := m) (s := N - 2 * m - 1)
    (by omega) (by omega)
  refine ⟨P, hP_pos, ?_⟩
  rw [show ((m : ZMod N)) = ((m : ℤ) : ZMod N) by simp, psiFunc_intCast hm (by omega) le_rfl]
  simp only [Int.cast_natCast, hP_eq]; push_cast
  rw [show 4 * (m : ℂ) + 2 - (N : ℂ) - 1 = (d : ℂ) - 1 by
    exact_mod_cast (show (4 * (m : ℤ) + 2 - (N : ℤ) - 1 : ℤ) = (d : ℤ) - 1 by omega)]

private lemma real_sqrt_nat_sq_cast (N : ℕ) : ((Real.sqrt N : ℂ)) ^ 2 = (N : ℂ) := by
  norm_cast; exact Real.sq_sqrt (Nat.cast_nonneg N)

private lemma eq_sqrt_of_sq_eq_of_pos {N : ℕ} (hN : 0 < N) {α : ℂ} (hsq : α ^ 2 = (N : ℂ))
    {lhs rhs : ℝ} (hlhs : 0 < lhs) (hrhs : 0 < rhs) (heval : (lhs : ℂ) = α * (rhs : ℂ)) :
    α = (Real.sqrt N : ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (real_sqrt_nat_sq_cast N).symm) with hpos | hneg
  · exact hpos
  · exfalso; rw [hneg] at heval; have hre := congrArg Complex.re heval
    rw [show (-(Real.sqrt N : ℂ) * (rhs : ℂ)) = ((-(Real.sqrt N * rhs) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re, Complex.ofReal_re] at hre
    have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN); nlinarith

private lemma eq_neg_I_sqrt_of_sq_eq_of_im_neg {N : ℕ} (hN : 0 < N) {α : ℂ}
    (hsq : α ^ 2 = (-Complex.I * (Real.sqrt N : ℂ)) ^ 2) {lhs rhs : ℝ} (hlhs : 0 < lhs)
    (hrhs : 0 < rhs) (heval : (1 / (2 * Complex.I)) * (lhs : ℂ) = α * (rhs : ℂ)) :
    α = -Complex.I * (Real.sqrt N : ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · exfalso; rw [hneg] at heval; have him := congrArg Complex.im heval
    have h1 : (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) * Complex.I := by
      field_simp [Complex.I_ne_zero]; norm_num [Complex.I_mul_I]
    rw [show (1 / (2 * Complex.I)) * (lhs : ℂ) = (((-(1 / 2 * lhs) : ℝ) : ℂ) * Complex.I) by
      rw [h1]; push_cast; ring,
      show -(-Complex.I * (Real.sqrt N : ℂ)) * (rhs : ℂ) =
        (((Real.sqrt N * rhs : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.mul_im, Complex.mul_im] at him
    simp at him; have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN); nlinarith

private lemma eigenfunc_of_dft_at_m {N m : ℕ} [NeZero N]
    {f : ZMod N → ℂ} (hf_mem : f ∈ restrictedDFTSubspace N m) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hf_sym : ∀ x, f (-x) = s * f x) {μ : ℂ} (hμ_sq : μ ^ 2 = s * (N : ℂ))
    (hf_at_m : 𝓕 f (m : ZMod N) = μ * f (m : ZMod N))
    (huniq : ∀ u ∈ restrictedDFTSubspace N m,
      (∀ x, u (-x) = s * u x) → 𝓕 u = (-μ) • u → u (m : ZMod N) = 0 → u = 0) :
    𝓕 f = μ • f := by
  let u := 𝓕 f - μ • f
  have hu_mem : u ∈ restrictedDFTSubspace N m :=
    Submodule.sub_mem _ (dft_mem_restrictedDFTSubspace hf_mem) (Submodule.smul_mem _ _ hf_mem)
  have hu_sym : ∀ x, u (-x) = s * u x := fun x ↦ by
    have h1 : 𝓕 f (-x) = s * 𝓕 f x := by
      have h2 := congrFun (dft_reflectOp N f) x
      rw [show reflectOp N f = s • f by ext y; exact hf_sym y, map_smul] at h2; exact h2.symm
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, hf_sym x]; ring
  have hdft2 : 𝓕 (𝓕 f) = (s * (N : ℂ)) • f := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact dft_dft_of_even (fun x ↦ by simpa using hf_sym x)
    · rw [neg_one_mul]; exact dft_dft_of_odd (fun x ↦ by simpa using hf_sym x)
  have hu_eig : 𝓕 u = (-μ) • u := by
    simp only [u, map_sub, map_smul, hdft2]
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination f x * hμ_sq.symm
  exact sub_eq_zero.mp (huniq u hu_mem hu_sym hu_eig (by simp [u, hf_at_m]))

/-! #### Case 1: `N = 4m + 1` (`d = 1`) -/

/-- Section 5, Case 1 (`N = 4m + 1`, `m ≥ 1`): `ψ_m` is an eigenfunction of `F_N` on `𝒞_m`
with eigenvalue `√N`. -/
theorem case1_eigenfunc {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m + 1) :
    𝓕 (psiFunc N m) = (Real.sqrt N : ℂ) • psiFunc N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  have hmem0 : psiFunc N m ∈ restrictedDFTSubspace N m := by
    rw [← extremalBasisVec_zero_eq]
    exact extremalBasisVec_mem_restrictedDFTSubspace hm (by omega) (by omega)
  obtain ⟨c, hc⟩ := mem_restrictedDFTSubspace_repr_sum (d := 1) le_rfl (by omega) hm
    (dft_mem_restrictedDFTSubspace hmem0)
  have hdft_eq : 𝓕 (psiFunc N m) = c 0 • psiFunc N m := by
    rw [hc, Fin.sum_univ_one]; simp
  have heven : ∀ x, psiFunc N m (-x) = psiFunc N m x := fun x ↦ by
    simpa using psiFunc_neg_of_four_sub (d := 1) le_rfl (by omega) hN hm x
  have hsq : c 0 ^ 2 = (N : ℂ) := by
    have h1 : 𝓕 (𝓕 (psiFunc N m)) (m : ZMod N) = c 0 ^ 2 * psiFunc N m (m : ZMod N) := by
      rw [hdft_eq, map_smul, hdft_eq, smul_smul, Pi.smul_apply, smul_eq_mul, sq]
    have h2 : 𝓕 (𝓕 (psiFunc N m)) (m : ZMod N) = (N : ℂ) * psiFunc N m (m : ZMod N) := by
      rw [dft_dft_of_even heven, Pi.smul_apply, smul_eq_mul]
    exact mul_right_cancel₀ (psiFunc_at_self_ne_zero hm) (h1.symm.trans h2)
  obtain ⟨P, hP_pos, hpsi_m⟩ := psiFunc_at_m_exp (d := 1) le_rfl (by omega) hm
  simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero,
    one_mul] at hpsi_m
  have heval : (((N : ℝ) * (1 / 2 : ℝ) ^ (N - 2 * m - 1) : ℝ) : ℂ) = c 0 * (P : ℂ) := by
    have h1 := congrFun hdft_eq (m : ZMod N)
    rw [dft_psiFunc_at_self hm, Pi.smul_apply, smul_eq_mul, hpsi_m] at h1; simpa using h1
  rw [hdft_eq, eq_sqrt_of_sq_eq_of_pos (by omega : 0 < N) hsq
    (mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (by norm_num) _)) hP_pos heval]

/-! #### Case 2: `N = 4m` (`d = 2`) -/

/-- Section 5, Case 2 (`N = 4m`): the explicit even eigenfunction
`x ↦ (1 / 2)(1 + ξ^{-x}) ψ_m(x)` of `F_N` on `𝒞_m` with eigenvalue `√N`. -/
noncomputable def case2EvenFunc (N m : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  (1 / 2 : ℂ) * (1 + ZMod.stdAddChar (-x)) * psiFunc N m x

/-- Section 5, Case 2 (`N = 4m`): the explicit odd eigenfunction
`x ↦ (1 / (2i))(1 - ξ^{-x}) ψ_m(x)` of `F_N` on `𝒞_m` with eigenvalue `-i√N`. -/
noncomputable def case2OddFunc (N m : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  (1 / (2 * Complex.I)) * (1 - ZMod.stdAddChar (-x)) * psiFunc N m x

theorem case2EvenFunc_eq_linearComb (N m : ℕ) [NeZero N] :
    case2EvenFunc N m = (1 / 2 : ℂ) • (extremalBasisVec N m 0 + extremalBasisVec N m 1) := by
  ext x; simp [case2EvenFunc]; ring

theorem case2OddFunc_eq_linearComb (N m : ℕ) [NeZero N] :
    case2OddFunc N m =
      (1 / (2 * Complex.I)) • (extremalBasisVec N m 0 - extremalBasisVec N m 1) := by
  ext x; simp [case2OddFunc]; ring

private lemma extremalBasisVec_mem_of_lt {N m k : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hk : k < 4 * m + 2 - N) : extremalBasisVec N m k ∈ restrictedDFTSubspace N m :=
  extremalBasisVec_mem_restrictedDFTSubspace hm (by omega) hk

private lemma case2_mem_comb {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m) (c s : ℂ) :
    c • (extremalBasisVec N m 0 + s • extremalBasisVec N m 1) ∈ restrictedDFTSubspace N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (extremalBasisVec_mem_of_lt hm (by omega))
    (Submodule.smul_mem _ _ (extremalBasisVec_mem_of_lt hm (by omega))))

theorem case2EvenFunc_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N]
    (hm1 : 1 ≤ m) (hN : N = 4 * m) :
    case2EvenFunc N m ∈ restrictedDFTSubspace N m := by
  rw [case2EvenFunc_eq_linearComb, ← one_smul ℂ (extremalBasisVec N m 1)]
  exact case2_mem_comb hm1 hN _ _

theorem case2OddFunc_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N]
    (hm1 : 1 ≤ m) (hN : N = 4 * m) :
    case2OddFunc N m ∈ restrictedDFTSubspace N m := by
  rw [case2OddFunc_eq_linearComb, sub_eq_add_neg, ← neg_one_smul ℂ (extremalBasisVec N m 1)]
  exact case2_mem_comb hm1 hN _ _

private lemma case2_eval_at_m {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m) :
    ∃ P : ℝ, 0 < P ∧
      case2EvenFunc N m (m : ZMod N) = ((Real.cos (Real.pi / 4) * P : ℝ) : ℂ) ∧
      case2OddFunc N m (m : ZMod N) = ((Real.sin (Real.pi / 4) * P : ℝ) : ℂ) := by
  have hm : 2 * m + 1 ≤ N := by omega
  obtain ⟨P, hP_pos, hpsi0⟩ := psiFunc_at_m_exp (d := 2) (by omega) (by omega) hm
  have hNC : (N : ℂ) = 4 * (m : ℂ) := by exact_mod_cast hN
  have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpsi_m : psiFunc N m (m : ZMod N) = Complex.exp (Real.pi * Complex.I / 4) * (P : ℂ) := by
    rw [hpsi0]; congr 2; rw [Nat.cast_ofNat, hNC]; field_simp [hmC_ne]; ring
  have hchar_m : ZMod.stdAddChar (-(m : ZMod N)) = Complex.exp (-Real.pi * Complex.I / 2) := by
    rw [show -(m : ZMod N) = ((-(m : ℤ) : ℤ) : ZMod N) by push_cast; ring, ZMod.stdAddChar_coe]
    congr 1; push_cast; rw [hNC]; field_simp [hmC_ne]; ring
  have h1 : Complex.exp (-Real.pi * Complex.I / 2) * Complex.exp (Real.pi * Complex.I / 4) =
      Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Real.pi * Complex.I / 4) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have hcos_id : (1 / 2 : ℂ) * (1 + Complex.exp (-Real.pi * Complex.I / 2)) *
      Complex.exp (Real.pi * Complex.I / 4) = (Real.cos (Real.pi / 4) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, ← h2, ← h1]; ring
  have hsin_id : (1 / (2 * Complex.I)) * (1 - Complex.exp (-Real.pi * Complex.I / 2)) *
      Complex.exp (Real.pi * Complex.I / 4) = (Real.sin (Real.pi / 4) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, ← h2, ← h1]
    field_simp [Complex.I_ne_zero]; norm_num [Complex.I_mul_I]
  exact ⟨P, hP_pos,
    by simp only [case2EvenFunc, hchar_m, hpsi_m, ← mul_assoc, hcos_id, Complex.ofReal_mul],
    by simp only [case2OddFunc, hchar_m, hpsi_m, ← mul_assoc, hsin_id, Complex.ofReal_mul]⟩

theorem case2EvenFunc_apply_m_ne_zero {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m) :
    case2EvenFunc N m (m : ZMod N) ≠ 0 := by
  obtain ⟨P, hP_pos, heven_m, _⟩ := case2_eval_at_m hm1 hN; rw [heven_m]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num [Real.cos_pi_div_four]) hP_pos.ne')

private lemma case2_reflect_coords {N m : ℕ} [NeZero N] (hN : N = 4 * m) (hm : 2 * m + 1 ≤ N)
    {g : ZMod N → ℂ} (hg : g ∈ restrictedDFTSubspace N m) {s : ℂ}
    (hs : reflectOp N g = s • g) :
    ∃ c₀ : ℂ, g = c₀ • extremalBasisVec N m 0 + (s * c₀) • extremalBasisVec N m 1 := by
  obtain ⟨c, hc⟩ := mem_restrictedDFTSubspace_repr_sum (d := 2) (by omega) (by omega) hm hg
  have hrefl_c : reflectOp N g = c 1 • extremalBasisVec N m 0 + c 0 • extremalBasisVec N m 1 := by
    rw [hc, Fin.sum_univ_two, map_add, map_smul, map_smul,
      reflectOp_extremalBasisVec (d := 2) (by omega) (by omega) (by omega) hm (by omega),
      reflectOp_extremalBasisVec (d := 2) (by omega) (by omega) (by omega) hm (by omega)]
    simp [add_comm]
  have hinj : ![c 1, c 0] = ![s * c 0, s * c 1] := by
    refine extremalBasisVec_coords_inj (d := 2) (by omega) (by omega) hm ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hsg : (s • g : ZMod N → ℂ) =
        (s * c 0) • extremalBasisVec N m 0 + (s * c 1) • extremalBasisVec N m 1 := by
      rw [hc, Fin.sum_univ_two]; ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa using hrefl_c.symm.trans (hs.trans hsg)
  have hc1 : c 1 = s * c 0 := by simpa using congrFun hinj 0
  refine ⟨c 0, ?_⟩; rw [hc, Fin.sum_univ_two, hc1]; simp

private lemma eigenval_sq_of_sym_at_m {N m : ℕ} [NeZero N] {f : ZMod N → ℂ} {s α : ℂ}
    (hsym : 𝓕 (𝓕 f) = (s * (N : ℂ)) • f) (hdft : 𝓕 f = α • f) (hfm : f (m : ZMod N) ≠ 0) :
    α ^ 2 = s * (N : ℂ) := by
  have h1 : 𝓕 (𝓕 f) (m : ZMod N) = α ^ 2 * f (m : ZMod N) := by
    rw [hdft, map_smul, hdft, smul_smul, Pi.smul_apply, smul_eq_mul, sq]
  have h2 : 𝓕 (𝓕 f) (m : ZMod N) = (s * (N : ℂ)) * f (m : ZMod N) := by
    rw [hsym, Pi.smul_apply, smul_eq_mul]
  exact mul_right_cancel₀ hfm (h1.symm.trans h2)

/-- Section 5, Case 2 (`N = 4m`): `case2EvenFunc N m` has eigenvalue `√N`. -/
theorem case2EvenFunc_eigenfunc {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m) :
    𝓕 (case2EvenFunc N m) = (Real.sqrt N : ℂ) • case2EvenFunc N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  have heven : ∀ x, case2EvenFunc N m (-x) = case2EvenFunc N m x := fun x ↦ by
    simp only [case2EvenFunc, neg_neg,
      psiFunc_neg_of_four_sub (d := 2) (by omega) (by omega) hN hm x]
    have h1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [show (((2 - 1 : ℕ) : ZMod N)) = 1 by norm_num, one_mul]
    linear_combination ((1 / 2 : ℂ) * psiFunc N m x) * h1
  obtain ⟨c₀, hc⟩ := case2_reflect_coords hN hm
    (dft_mem_restrictedDFTSubspace (case2EvenFunc_mem_restrictedDFTSubspace hm1 hN))
    (by rw [one_smul, ← dft_reflectOp]; congr 1; ext x; exact heven x)
  have hdft_eq : 𝓕 (case2EvenFunc N m) = (2 * c₀) • case2EvenFunc N m := by
    rw [hc, one_mul, case2EvenFunc_eq_linearComb]; ext x; simp [smul_eq_mul]; ring
  have hsq : (2 * c₀) ^ 2 = (N : ℂ) := by
    simpa [one_mul] using eigenval_sq_of_sym_at_m (s := 1)
      (by rw [one_mul]; exact dft_dft_of_even heven) hdft_eq (case2EvenFunc_apply_m_ne_zero hm1 hN)
  obtain ⟨P, hP_pos, heven_m, _⟩ := case2_eval_at_m hm1 hN
  have heval : (((1 / 2 : ℝ) * ((N : ℝ) * (1 / 2 : ℝ) ^ (N - 2 * m - 1)) : ℝ) : ℂ) =
      (2 * c₀) * ((Real.cos (Real.pi / 4) * P : ℝ) : ℂ) := by
    have h1 := congrFun hdft_eq (m : ZMod N)
    rw [Pi.smul_apply, smul_eq_mul, heven_m, case2EvenFunc_eq_linearComb, map_smul, map_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      dft_extremalBasisVec_at_self_of_pos hm le_rfl (by omega),
      extremalBasisVec_zero_eq N m,
      dft_psiFunc_at_self hm, add_zero] at h1
    simpa using h1
  rw [hdft_eq, eq_sqrt_of_sq_eq_of_pos (by omega : 0 < N) hsq
    (mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (by norm_num) _)))
    (mul_pos (by norm_num [Real.cos_pi_div_four]) hP_pos) heval]

/-- Section 5, Case 2 (`N = 4m`): `case2OddFunc N m` has eigenvalue `-i√N`. -/
theorem case2OddFunc_eigenfunc {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m) :
    𝓕 (case2OddFunc N m) = (-Complex.I * (Real.sqrt N : ℂ)) • case2OddFunc N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  have hodd : ∀ x, case2OddFunc N m (-x) = -case2OddFunc N m x := fun x ↦ by
    simp only [case2OddFunc, neg_neg,
      psiFunc_neg_of_four_sub (d := 2) (by omega) (by omega) hN hm x]
    have h1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [show (((2 - 1 : ℕ) : ZMod N)) = 1 by norm_num, one_mul]
    linear_combination (-(1 / (2 * Complex.I)) * psiFunc N m x) * h1
  obtain ⟨c₀, hc⟩ := case2_reflect_coords hN hm
    (dft_mem_restrictedDFTSubspace (case2OddFunc_mem_restrictedDFTSubspace hm1 hN))
    (by rw [neg_one_smul, ← dft_reflectOp,
          show reflectOp N (case2OddFunc N m) = -case2OddFunc N m by ext x; exact hodd x, map_neg])
  have hdft_eq : 𝓕 (case2OddFunc N m) = (2 * Complex.I * c₀) • case2OddFunc N m := by
    rw [hc, neg_one_mul, neg_smul, ← sub_eq_add_neg, case2OddFunc_eq_linearComb]
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [Complex.I_ne_zero]
  obtain ⟨P, hP_pos, _, hodd_m⟩ := case2_eval_at_m hm1 hN
  have hodd_m_ne : case2OddFunc N m (m : ZMod N) ≠ 0 := by
    rw [hodd_m]; exact Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num [Real.sin_pi_div_four]) hP_pos.ne')
  have hsq : (2 * Complex.I * c₀) ^ 2 = (-Complex.I * (Real.sqrt N : ℂ)) ^ 2 := by
    have h3 := eigenval_sq_of_sym_at_m (s := -1)
      (by rw [neg_one_mul]; exact dft_dft_of_odd hodd) hdft_eq hodd_m_ne
    rw [h3, mul_pow, neg_sq, Complex.I_sq, real_sqrt_nat_sq_cast]
  have heval : (1 / (2 * Complex.I)) *
      (((N : ℝ) * (1 / 2 : ℝ) ^ (N - 2 * m - 1) : ℝ) : ℂ) =
      (2 * Complex.I * c₀) * ((Real.sin (Real.pi / 4) * P : ℝ) : ℂ) := by
    have h1 := congrFun hdft_eq (m : ZMod N)
    rw [Pi.smul_apply, smul_eq_mul, hodd_m, case2OddFunc_eq_linearComb, map_smul, map_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      dft_extremalBasisVec_at_self_of_pos hm le_rfl (by omega),
      extremalBasisVec_zero_eq N m,
      dft_psiFunc_at_self hm, sub_zero] at h1
    simpa using h1
  rw [hdft_eq, eq_neg_I_sqrt_of_sq_eq_of_im_neg (by omega : 0 < N) hsq
    (mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (by norm_num) _))
    (mul_pos (by norm_num [Real.sin_pi_div_four]) hP_pos) heval]

/-! #### Case 3: `N = 4m - 1` (`d = 3`) -/

/-- Section 5, Case 3 (`N = 4m - 1`): the explicit odd eigenfunction
`x ↦ (1 / (2i))(1 - ξ^{-2x}) ψ_m(x)` of `F_N` on `𝒞_m` with eigenvalue `-i√N`. -/
noncomputable def case3OddFunc (N m : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  (1 / (2 * Complex.I)) * (1 - ZMod.stdAddChar (-((2 : ZMod N) * x))) * psiFunc N m x

/-- Coefficient `c_+ = -2 cos(2π m / N) + 2 sin(2π m / N)` in Case 3 (Equation (5.5)). -/
noncomputable def case3EvenCoeffPlus (N m : ℕ) : ℂ :=
  ((-2 * Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) +
    2 * Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ)

/-- Coefficient `c_- = -2 cos(2π m / N) - 2 sin(2π m / N)` in Case 3 (Equation (5.5)). -/
noncomputable def case3EvenCoeffMinus (N m : ℕ) : ℂ :=
  ((-2 * Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) -
    2 * Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ)

/-- Section 5, Case 3 (`N = 4m - 1`): explicit even eigenfunction with eigenvalue `√N`. -/
noncomputable def case3EvenFuncPlus (N m : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  (1 + case3EvenCoeffPlus N m * ZMod.stdAddChar (-x) +
    ZMod.stdAddChar (-((2 : ZMod N) * x))) * psiFunc N m x

/-- Section 5, Case 3 (`N = 4m - 1`): explicit even eigenfunction with eigenvalue `-√N`. -/
noncomputable def case3EvenFuncMinus (N m : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  (1 + case3EvenCoeffMinus N m * ZMod.stdAddChar (-x) +
    ZMod.stdAddChar (-((2 : ZMod N) * x))) * psiFunc N m x

theorem case3OddFunc_eq_linearComb (N m : ℕ) [NeZero N] :
    case3OddFunc N m =
      (1 / (2 * Complex.I)) • (extremalBasisVec N m 0 - extremalBasisVec N m 2) := by
  ext x; simp [case3OddFunc]; ring

private lemma case3Even_comb (N m : ℕ) [NeZero N] (c : ℂ) :
    (fun x ↦ (1 + c * ZMod.stdAddChar (-x) + ZMod.stdAddChar (-((2 : ZMod N) * x))) *
      psiFunc N m x) =
      extremalBasisVec N m 0 + c • extremalBasisVec N m 1 + extremalBasisVec N m 2 := by
  ext x; simp; ring

theorem case3EvenFuncPlus_eq_linearComb (N m : ℕ) [NeZero N] :
    case3EvenFuncPlus N m = extremalBasisVec N m 0 +
      case3EvenCoeffPlus N m • extremalBasisVec N m 1 + extremalBasisVec N m 2 :=
  case3Even_comb N m _

theorem case3EvenFuncMinus_eq_linearComb (N m : ℕ) [NeZero N] :
    case3EvenFuncMinus N m = extremalBasisVec N m 0 +
      case3EvenCoeffMinus N m • extremalBasisVec N m 1 + extremalBasisVec N m 2 :=
  case3Even_comb N m _

theorem case3OddFunc_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m)
    (hN : N = 4 * m - 1) : case3OddFunc N m ∈ restrictedDFTSubspace N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  rw [case3OddFunc_eq_linearComb]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (extremalBasisVec_mem_of_lt hm (by omega)) (extremalBasisVec_mem_of_lt hm (by omega)))

private lemma case3Even_mem {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) (c : ℂ) :
    (fun x ↦ (1 + c * ZMod.stdAddChar (-x) + ZMod.stdAddChar (-((2 : ZMod N) * x))) *
      psiFunc N m x) ∈ restrictedDFTSubspace N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  rw [case3Even_comb]
  exact Submodule.add_mem _ (Submodule.add_mem _ (extremalBasisVec_mem_of_lt hm (by omega))
    (Submodule.smul_mem _ _ (extremalBasisVec_mem_of_lt hm (by omega))))
    (extremalBasisVec_mem_of_lt hm (by omega))

theorem case3EvenFuncPlus_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m)
    (hN : N = 4 * m - 1) : case3EvenFuncPlus N m ∈ restrictedDFTSubspace N m :=
  case3Even_mem hm1 hN _

theorem case3EvenFuncMinus_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m)
    (hN : N = 4 * m - 1) : case3EvenFuncMinus N m ∈ restrictedDFTSubspace N m :=
  case3Even_mem hm1 hN _

private lemma case3Odd_eval_at_m {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) :
    ∃ P : ℝ, 0 < P ∧
      case3OddFunc N m (m : ZMod N) =
        ((Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) * P : ℝ) : ℂ) := by
  have hm : 2 * m + 1 ≤ N := by omega
  obtain ⟨P, hP_pos, hpsi0⟩ := psiFunc_at_m_exp (d := 3) (by omega) (by omega) hm
  have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpsi_m : psiFunc N m (m : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) * (P : ℂ) := by
    rw [hpsi0]; congr 2; push_cast; ring
  have hchar_m : ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) =
      Complex.exp (-4 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) := by
    rw [show -((2 : ZMod N) * (m : ZMod N)) = ((-2 * (m : ℤ) : ℤ) : ZMod N) by push_cast; ring,
      ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  have h1 : Complex.exp (-4 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
      Complex.exp (-((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hNC_ne]; ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
      Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hsin_id : (1 / (2 * Complex.I)) *
      (1 - Complex.exp (-4 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
      (Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, ← h2, ← h1]
    field_simp [Complex.I_ne_zero]; norm_num [Complex.I_mul_I]
  exact ⟨P, hP_pos,
    by simp only [case3OddFunc, hchar_m, hpsi_m, ← mul_assoc, hsin_id, Complex.ofReal_mul]⟩

private lemma case3_reflect_coords {N m : ℕ} [NeZero N] (hN : N = 4 * m - 1) (hm : 2 * m + 1 ≤ N)
    {g : ZMod N → ℂ} (hg : g ∈ restrictedDFTSubspace N m) {s : ℂ}
    (hs : reflectOp N g = s • g) :
    ∃ c₀ c₁ : ℂ, g = c₀ • extremalBasisVec N m 0 + c₁ • extremalBasisVec N m 1 +
      (s * c₀) • extremalBasisVec N m 2 ∧ c₁ = s * c₁ := by
  obtain ⟨c, hc⟩ := mem_restrictedDFTSubspace_repr_sum (d := 3) (by omega) (by omega) hm hg
  have hrefl_k := fun k (hk : k < 3) ↦
    reflectOp_extremalBasisVec (d := 3) (by omega) (by omega) (by omega) hm hk
  have hrefl_c : reflectOp N g = c 2 • extremalBasisVec N m 0 + c 1 • extremalBasisVec N m 1 +
      c 0 • extremalBasisVec N m 2 := by
    rw [hc, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
      Fin.val_zero, Fin.val_one, Fin.val_two, hrefl_k 0 (by omega), hrefl_k 1 (by omega),
      hrefl_k 2 (by omega)]
    ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hinj : ![c 2, c 1, c 0] = ![s * c 0, s * c 1, s * c 2] := by
    refine extremalBasisVec_coords_inj (d := 3) (by omega) (by omega) hm ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hsg : (s • g : ZMod N → ℂ) = (s * c 0) • extremalBasisVec N m 0 +
        (s * c 1) • extremalBasisVec N m 1 + (s * c 2) • extremalBasisVec N m 2 := by
      rw [hc, Fin.sum_univ_three]; ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa using hrefl_c.symm.trans (hs.trans hsg)
  refine ⟨c 0, c 1, ?_, by simpa using congrFun hinj 1⟩
  rw [hc, Fin.sum_univ_three, show c 2 = s * c 0 by simpa using congrFun hinj 0]; simp

private lemma dft_comb3_at_m {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N) (hN : N = 4 * m - 1)
    (c : ℂ) :
    𝓕 (extremalBasisVec N m 0 + c • extremalBasisVec N m 1 + extremalBasisVec N m 2)
      (m : ZMod N) = 𝓕 (psiFunc N m) (m : ZMod N) := by
  rw [map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dft_extremalBasisVec_at_self_of_pos (k := 1) hm le_rfl (by omega),
    dft_extremalBasisVec_at_self_of_pos (k := 2) hm (by omega) (by omega),
    extremalBasisVec_zero_eq N m]; ring

/-- Section 5, Case 3 (`N = 4m - 1`): `case3OddFunc N m` has eigenvalue `-i√N`. -/
theorem case3OddFunc_eigenfunc {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) :
    𝓕 (case3OddFunc N m) = (-Complex.I * (Real.sqrt N : ℂ)) • case3OddFunc N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  have hodd : ∀ x, case3OddFunc N m (-x) = -case3OddFunc N m x := fun x ↦ by
    simp only [case3OddFunc, mul_neg, neg_neg,
      psiFunc_neg_of_four_sub (d := 3) (by omega) (by omega) hN hm x]
    have h1 : ZMod.stdAddChar ((2 : ZMod N) * x) * ZMod.stdAddChar (-((2 : ZMod N) * x)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [show (((3 - 1 : ℕ) : ZMod N)) = (2 : ZMod N) by norm_num]
    linear_combination (-(1 / (2 * Complex.I)) * psiFunc N m x) * h1
  obtain ⟨c₀, c₁, hc, hc1_eq⟩ := case3_reflect_coords hN hm
    (dft_mem_restrictedDFTSubspace (case3OddFunc_mem_restrictedDFTSubspace hm1 hN))
    (by rw [neg_one_smul, ← dft_reflectOp,
          show reflectOp N (case3OddFunc N m) = -case3OddFunc N m by ext x; exact hodd x, map_neg])
  have hc1 : c₁ = 0 := by linear_combination hc1_eq / 2
  have hdft_eq : 𝓕 (case3OddFunc N m) = (2 * Complex.I * c₀) • case3OddFunc N m := by
    rw [hc, hc1, zero_smul, add_zero, neg_one_mul, neg_smul, ← sub_eq_add_neg,
      case3OddFunc_eq_linearComb]
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [Complex.I_ne_zero]
  obtain ⟨P, hP_pos, hodd_m⟩ := case3Odd_eval_at_m hm1 hN
  have hsin_pos : 0 < Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_lt : 2 * (m : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 * m < N by omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos]))
  have hodd_m_ne : case3OddFunc N m (m : ZMod N) ≠ 0 := by
    rw [hodd_m]; exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hsin_pos.ne' hP_pos.ne')
  have hsq : (2 * Complex.I * c₀) ^ 2 = (-Complex.I * (Real.sqrt N : ℂ)) ^ 2 := by
    have h3 := eigenval_sq_of_sym_at_m (s := -1)
      (by rw [neg_one_mul]; exact dft_dft_of_odd hodd) hdft_eq hodd_m_ne
    rw [h3, mul_pow, neg_sq, Complex.I_sq,
      show ((Real.sqrt N : ℂ)) ^ 2 = (N : ℂ) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)]
  have heval : (1 / (2 * Complex.I)) * (((N : ℝ) * (1 / 2 : ℝ) ^ (N - 2 * m - 1) : ℝ) : ℂ) =
      (2 * Complex.I * c₀) * ((Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) * P : ℝ) : ℂ) := by
    have h1 := congrFun hdft_eq (m : ZMod N)
    rw [Pi.smul_apply, smul_eq_mul, hodd_m, case3OddFunc_eq_linearComb, map_smul, map_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      dft_extremalBasisVec_at_self_of_pos (k := 2) hm (by omega) (by omega),
      extremalBasisVec_zero_eq N m,
      dft_psiFunc_at_self hm, sub_zero] at h1
    simpa using h1
  rw [hdft_eq, eq_neg_I_sqrt_of_sq_eq_of_im_neg (by omega : 0 < N) hsq
    (mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (by norm_num) _))
    (mul_pos hsin_pos hP_pos) heval]

private lemma case3_even_eigenvector_unique {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m)
    (hN : N = 4 * m - 1) {u : ZMod N → ℂ} (hu_mem : u ∈ restrictedDFTSubspace N m)
    (hu_even : ∀ x, u (-x) = 1 * u x) {μ : ℂ} (hu_eig : 𝓕 u = μ • u)
    (hu_m : u (m : ZMod N) = 0) : u = 0 := by
  have hm : 2 * m + 1 ≤ N := by omega
  obtain ⟨c₀, c₁, hc, _⟩ := case3_reflect_coords hN hm hu_mem (by ext x; exact hu_even x)
  have hc0_zero : c₀ = 0 := by
    have hev := congrFun hu_eig (m : ZMod N)
    rw [Pi.smul_apply, smul_eq_mul, hu_m, mul_zero, hc, map_add, map_add, map_smul, map_smul,
      map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dft_extremalBasisVec_at_self_of_pos (k := 1) hm le_rfl (by omega),
      dft_extremalBasisVec_at_self_of_pos (k := 2) hm (by omega) (by omega),
      extremalBasisVec_zero_eq N m] at hev
    have hev' : c₀ * 𝓕 (psiFunc N m) (m : ZMod N) = 0 := by linear_combination hev
    refine (mul_eq_zero.mp hev').resolve_right ?_
    rw [dft_psiFunc_at_self hm]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) (pow_ne_zero _ (by norm_num))
  have hc1_zero : c₁ = 0 := by
    have hev := congrFun hc (m : ZMod N)
    rw [hu_m, hc0_zero, zero_smul, mul_zero, zero_smul, zero_add, add_zero] at hev
    have he1_ne : extremalBasisVec N m 1 (m : ZMod N) ≠ 0 := by
      simp only [extremalBasisVec_apply_eq]
      refine mul_ne_zero (fun h0 ↦ ?_) (psiFunc_at_self_ne_zero hm)
      have hn := (ZMod.stdAddChar (N := N)).norm_apply (-(((1 : ℕ) : ZMod N) * (m : ZMod N)))
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    exact (mul_eq_zero.mp hev.symm).resolve_right he1_ne
  rw [hc, hc0_zero, hc1_zero]; simp

private lemma case3_coeff_at_m {N m : ℕ} [NeZero N] :
    (1 + case3EvenCoeffPlus N m * ZMod.stdAddChar (-(m : ZMod N)) +
        ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) =
      -Complex.I * (1 - ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))))) ∧
    (1 + case3EvenCoeffMinus N m * ZMod.stdAddChar (-(m : ZMod N)) +
        ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) =
      Complex.I * (1 - ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))))) := by
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
  set E : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set Em : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hEmE : Em * E = 1 := by
    simp only [Em, E, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hchar1 : ZMod.stdAddChar (-(m : ZMod N)) = Em := by
    rw [show -(m : ZMod N) = ((-(m : ℤ) : ℤ) : ZMod N) by push_cast; ring, ZMod.stdAddChar_coe]
    simp only [Em, θ]; congr 1; push_cast; ring
  have hchar2 : ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) = Em * Em := by
    rw [show -((2 : ZMod N) * (m : ZMod N)) = ((-2 * (m : ℤ) : ℤ) : ZMod N) by push_cast; ring,
      ZMod.stdAddChar_coe]
    simp only [Em, θ, ← Complex.exp_add]; congr 1; push_cast; ring
  have hθ : (θ : ℂ) = 2 * Real.pi * (m : ℂ) / (N : ℂ) := by simp [θ]
  have hcos : (Real.cos θ : ℂ) = (E + Em) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; simp only [E, Em, hθ, neg_mul]
  have hsin : (Real.sin θ : ℂ) = (Em - E) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]; simp only [E, Em, hθ, neg_mul]
  refine ⟨?_, ?_⟩
  · simp only [case3EvenCoeffPlus, hchar1, hchar2]
    change 1 + ((-2 * Real.cos θ + 2 * Real.sin θ : ℝ) : ℂ) * Em + Em * Em =
      -Complex.I * (1 - Em * Em)
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, hcos, hsin]; linear_combination -(1 + Complex.I) * hEmE
  · simp only [case3EvenCoeffMinus, hchar1, hchar2]
    change 1 + ((-2 * Real.cos θ - 2 * Real.sin θ : ℝ) : ℂ) * Em + Em * Em =
      Complex.I * (1 - Em * Em)
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, hcos, hsin]; linear_combination -(1 - Complex.I) * hEmE

private lemma case3_even_even_helper {N m : ℕ} [NeZero N] (c : ℂ) (x : ZMod N) :
    (1 + c * ZMod.stdAddChar x + ZMod.stdAddChar ((2 : ZMod N) * x)) *
        (ZMod.stdAddChar (-((2 : ZMod N) * x)) * psiFunc N m x) =
      1 * ((1 + c * ZMod.stdAddChar (-x) +
        ZMod.stdAddChar (-((2 : ZMod N) * x))) * psiFunc N m x) := by
  have h1 : ZMod.stdAddChar ((2 : ZMod N) * x) * ZMod.stdAddChar (-((2 : ZMod N) * x)) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ZMod.stdAddChar x * ZMod.stdAddChar (-((2 : ZMod N) * x)) = ZMod.stdAddChar (-x) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  linear_combination (psiFunc N m x) * h1 + (c * psiFunc N m x) * h2

private lemma case3_dft_psi_at_m {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) :
    𝓕 (psiFunc N m) (m : ZMod N) = (-Complex.I * (Real.sqrt N : ℂ)) *
      (1 - ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N)))) * psiFunc N m (m : ZMod N) := by
  have hm : 2 * m + 1 ≤ N := by omega
  have hev := congrFun (case3OddFunc_eigenfunc hm1 hN) (m : ZMod N)
  rw [Pi.smul_apply, smul_eq_mul] at hev; dsimp only [case3OddFunc] at hev
  rw [case3OddFunc_eq_linearComb, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    dft_extremalBasisVec_at_self_of_pos (k := 2) hm (by omega) (by omega),
    extremalBasisVec_zero_eq N m, sub_zero] at hev
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  calc 𝓕 (psiFunc N m) (m : ZMod N)
    _ = (2 * Complex.I) * ((1 / (2 * Complex.I)) * 𝓕 (psiFunc N m) (m : ZMod N)) := by
        field_simp [h2I]
    _ = _ := by rw [hev]; field_simp [h2I]

/-- Section 5, Case 3 (`N = 4m - 1`): `case3EvenFuncPlus N m` has eigenvalue `√N`. -/
theorem case3EvenFuncPlus_eigenfunc {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) :
    𝓕 (case3EvenFuncPlus N m) = (Real.sqrt N : ℂ) • case3EvenFuncPlus N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  refine eigenfunc_of_dft_at_m (case3EvenFuncPlus_mem_restrictedDFTSubspace hm1 hN) (Or.inl rfl)
    (fun x ↦ ?_) (by rw [one_mul]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)) ?_
    (fun u hu hu_e hu_eig ↦ case3_even_eigenvector_unique hm1 hN hu hu_e hu_eig)
  · simp only [case3EvenFuncPlus, neg_neg, mul_neg,
      psiFunc_neg_of_four_sub (d := 3) (by omega) (by omega) hN hm x,
      show (((3 - 1 : ℕ) : ZMod N)) = (2 : ZMod N) by norm_num]
    exact case3_even_even_helper (case3EvenCoeffPlus N m) x
  · rw [case3EvenFuncPlus_eq_linearComb, dft_comb3_at_m hm hN, case3_dft_psi_at_m hm1 hN,
      ← case3EvenFuncPlus_eq_linearComb]
    dsimp only [case3EvenFuncPlus]; rw [case3_coeff_at_m.1]; ring

theorem case3EvenFuncPlus_apply_m_ne_zero {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) :
    case3EvenFuncPlus N m (m : ZMod N) ≠ 0 := by
  have hm : 2 * m + 1 ≤ N := by omega
  have hev := congrFun (case3EvenFuncPlus_eigenfunc hm1 hN) (m : ZMod N)
  rw [case3EvenFuncPlus_eq_linearComb, dft_comb3_at_m hm hN, dft_psiFunc_at_self hm,
    ← case3EvenFuncPlus_eq_linearComb, Pi.smul_apply, smul_eq_mul] at hev
  intro h0; rw [h0, mul_zero] at hev
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) (pow_ne_zero _ (by norm_num)) hev

private lemma real_sqrt_nat_ne_zero {N : ℕ} (hN : 0 < N) : (Real.sqrt N : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN))

/-- Section 5, Case 3 (`N = 4m - 1`): `case3EvenFuncMinus N m` has eigenvalue `-√N`. -/
theorem case3EvenFuncMinus_eigenfunc {N m : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hN : N = 4 * m - 1) :
    𝓕 (case3EvenFuncMinus N m) = (-(Real.sqrt N : ℂ)) • case3EvenFuncMinus N m := by
  have hm : 2 * m + 1 ≤ N := by omega
  refine eigenfunc_of_dft_at_m (case3EvenFuncMinus_mem_restrictedDFTSubspace hm1 hN) (Or.inl rfl)
    (fun x ↦ ?_) (by linear_combination real_sqrt_nat_sq_cast N) ?_
    (fun u hu hu_e hu_eig ↦ case3_even_eigenvector_unique hm1 hN hu hu_e hu_eig)
  · simp only [case3EvenFuncMinus, neg_neg, mul_neg,
      psiFunc_neg_of_four_sub (d := 3) (by omega) (by omega) hN hm x,
      show (((3 - 1 : ℕ) : ZMod N)) = (2 : ZMod N) by norm_num]
    exact case3_even_even_helper (case3EvenCoeffMinus N m) x
  · rw [case3EvenFuncMinus_eq_linearComb, dft_comb3_at_m hm hN, case3_dft_psi_at_m hm1 hN,
      ← case3EvenFuncMinus_eq_linearComb]
    dsimp only [case3EvenFuncMinus]; rw [case3_coeff_at_m.2]; ring

/-! #### Case 4: `N = 4m - 2` (`m ≥ 2`, `d = 4`) -/

/-- Denominator `ξ^{-m} + ξ^{-2m}` for the Case 4 even eigenfunction coefficients. -/
noncomputable def case4DenomEven (N m : ℕ) [NeZero N] : ℂ :=
  ZMod.stdAddChar (-(m : ZMod N)) + ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N)))

/-- Denominator `ξ^{-m} - ξ^{-2m}` for the Case 4 odd eigenfunction coefficients. -/
noncomputable def case4DenomOdd (N m : ℕ) [NeZero N] : ℂ :=
  ZMod.stdAddChar (-(m : ZMod N)) - ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N)))

/-- Parametric Case 4 even ansatz `(1 + c ξ^{-x} + c ξ^{-2x} + ξ^{-3x}) ψ_m(x)`. -/
noncomputable def case4EvenFunc (N m : ℕ) [NeZero N] (c : ℂ) (x : ZMod N) : ℂ :=
  (1 + c * ZMod.stdAddChar (-x) + c * ZMod.stdAddChar (-((2 : ZMod N) * x)) +
    ZMod.stdAddChar (-((3 : ZMod N) * x))) * psiFunc N m x

/-- Parametric Case 4 odd ansatz `(1 + c ξ^{-x} - c ξ^{-2x} - ξ^{-3x}) ψ_m(x)`. -/
noncomputable def case4OddFunc (N m : ℕ) [NeZero N] (c : ℂ) (x : ZMod N) : ℂ :=
  (1 + c * ZMod.stdAddChar (-x) - c * ZMod.stdAddChar (-((2 : ZMod N) * x)) -
    ZMod.stdAddChar (-((3 : ZMod N) * x))) * psiFunc N m x

/-- Coefficient `c` for the Case 4 even eigenfunction with eigenvalue `√N` (Section 5, Case 4). -/
noncomputable def case4EvenCoeffPlus (N m : ℕ) [NeZero N] : ℂ :=
  (𝓕 (psiFunc N m) (m : ZMod N) / ((Real.sqrt N : ℂ) * psiFunc N m (m : ZMod N)) -
    (1 + ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N))))) / case4DenomEven N m

/-- Coefficient `c` for the Case 4 even eigenfunction with eigenvalue `-√N` (Section 5, Case 4). -/
noncomputable def case4EvenCoeffMinus (N m : ℕ) [NeZero N] : ℂ :=
  (𝓕 (psiFunc N m) (m : ZMod N) / ((-(Real.sqrt N : ℂ)) * psiFunc N m (m : ZMod N)) -
    (1 + ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N))))) / case4DenomEven N m

/-- Coefficient `c` for the Case 4 odd eigenfunction with eigenvalue `i√N` (Section 5, Case 4). -/
noncomputable def case4OddCoeffPlus (N m : ℕ) [NeZero N] : ℂ :=
  (𝓕 (psiFunc N m) (m : ZMod N) / ((Complex.I * (Real.sqrt N : ℂ)) * psiFunc N m (m : ZMod N)) -
    (1 - ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N))))) / case4DenomOdd N m

/-- Coefficient `c` for the Case 4 odd eigenfunction with eigenvalue `-i√N` (Section 5, Case 4). -/
noncomputable def case4OddCoeffMinus (N m : ℕ) [NeZero N] : ℂ :=
  (𝓕 (psiFunc N m) (m : ZMod N) / ((-Complex.I * (Real.sqrt N : ℂ)) * psiFunc N m (m : ZMod N)) -
    (1 - ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N))))) / case4DenomOdd N m

/-- Section 5, Case 4 (`N = 4m - 2`): explicit even eigenfunction with eigenvalue `√N`. -/
noncomputable def case4EvenFuncPlus (N m : ℕ) [NeZero N] : ZMod N → ℂ :=
  case4EvenFunc N m (case4EvenCoeffPlus N m)

/-- Section 5, Case 4 (`N = 4m - 2`): explicit even eigenfunction with eigenvalue `-√N`. -/
noncomputable def case4EvenFuncMinus (N m : ℕ) [NeZero N] : ZMod N → ℂ :=
  case4EvenFunc N m (case4EvenCoeffMinus N m)

/-- Section 5, Case 4 (`N = 4m - 2`): explicit odd eigenfunction with eigenvalue `i√N`. -/
noncomputable def case4OddFuncPlus (N m : ℕ) [NeZero N] : ZMod N → ℂ :=
  case4OddFunc N m (case4OddCoeffPlus N m)

/-- Section 5, Case 4 (`N = 4m - 2`): explicit odd eigenfunction with eigenvalue `-i√N`. -/
noncomputable def case4OddFuncMinus (N m : ℕ) [NeZero N] : ZMod N → ℂ :=
  case4OddFunc N m (case4OddCoeffMinus N m)

private lemma case4EvenFunc_eq_linearComb (N m : ℕ) [NeZero N] (c : ℂ) :
    case4EvenFunc N m c = extremalBasisVec N m 0 + c • extremalBasisVec N m 1 +
      c • extremalBasisVec N m 2 + extremalBasisVec N m 3 := by
  ext x; simp [case4EvenFunc]; ring

private lemma case4OddFunc_eq_linearComb (N m : ℕ) [NeZero N] (c : ℂ) :
    case4OddFunc N m c = extremalBasisVec N m 0 + c • extremalBasisVec N m 1 -
      c • extremalBasisVec N m 2 - extremalBasisVec N m 3 := by
  ext x; simp [case4OddFunc]; ring

private lemma case4_comb_mem {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N) (hN : N = 4 * m - 2)
    (c₁ c₂ c₃ : ℂ) :
    extremalBasisVec N m 0 + c₁ • extremalBasisVec N m 1 + c₂ • extremalBasisVec N m 2 +
      c₃ • extremalBasisVec N m 3 ∈ restrictedDFTSubspace N m := by
  have hmem := fun k (hk : k < 4) ↦ extremalBasisVec_mem_of_lt (k := k) hm (by omega)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hmem 0 (by omega))
    (Submodule.smul_mem _ _ (hmem 1 (by omega))))
    (Submodule.smul_mem _ _ (hmem 2 (by omega)))) (Submodule.smul_mem _ _ (hmem 3 (by omega)))

private lemma case4EvenFunc_mem {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) (c : ℂ) :
    case4EvenFunc N m c ∈ restrictedDFTSubspace N m := by
  rw [case4EvenFunc_eq_linearComb, ← one_smul ℂ (extremalBasisVec N m 3)]
  exact case4_comb_mem (by omega) hN c c 1

private lemma case4OddFunc_mem {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) (c : ℂ) :
    case4OddFunc N m c ∈ restrictedDFTSubspace N m := by
  rw [show case4OddFunc N m c = extremalBasisVec N m 0 + c • extremalBasisVec N m 1 +
      (-c) • extremalBasisVec N m 2 + (-1 : ℂ) • extremalBasisVec N m 3 by
    rw [case4OddFunc_eq_linearComb]; ext x; simp; ring]
  exact case4_comb_mem (by omega) hN _ _ _

theorem case4EvenFuncPlus_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m)
    (hN : N = 4 * m - 2) : case4EvenFuncPlus N m ∈ restrictedDFTSubspace N m :=
  case4EvenFunc_mem hm2 hN _

theorem case4EvenFuncMinus_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m)
    (hN : N = 4 * m - 2) : case4EvenFuncMinus N m ∈ restrictedDFTSubspace N m :=
  case4EvenFunc_mem hm2 hN _

theorem case4OddFuncPlus_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m)
    (hN : N = 4 * m - 2) : case4OddFuncPlus N m ∈ restrictedDFTSubspace N m :=
  case4OddFunc_mem hm2 hN _

theorem case4OddFuncMinus_mem_restrictedDFTSubspace {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m)
    (hN : N = 4 * m - 2) : case4OddFuncMinus N m ∈ restrictedDFTSubspace N m :=
  case4OddFunc_mem hm2 hN _

private lemma case4_char_neg_two_m_ne_one {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) :
    ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) ≠ 1 := by
  intro h1
  rw [show -((2 : ZMod N) * (m : ZMod N)) = ((-2 * (m : ℤ) : ℤ) : ZMod N) by push_cast; ring,
    ZMod.stdAddChar_coe, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  push_cast at hk; rw [zero_add] at hk
  have hmul := congrArg (· * (N : ℂ)) hk; rw [div_mul_cancel₀ _ hNC] at hmul
  have hk_int : (-2 * (m : ℤ) : ℤ) = k * (N : ℤ) := Int.cast_injective
    (by push_cast; exact mul_left_cancel₀ h2piI (by linear_combination hmul) :
      ((-2 * (m : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ))
  have hdvd : (N : ℤ) ∣ (-2 * (m : ℤ) : ℤ) := ⟨k, by linarith⟩
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩); omega

private lemma case4Denom_ne_zero {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2)
    {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ZMod.stdAddChar (-(m : ZMod N)) + s * ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) ≠ 0 := by
  set z := ZMod.stdAddChar (-(m : ZMod N))
  have hz2 : ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N))) = z * z := by
    rw [show -((2 : ZMod N) * (m : ZMod N)) = (-(m : ZMod N)) + (-(m : ZMod N)) by ring,
      AddChar.map_add_eq_mul]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hn := (ZMod.stdAddChar (N := N)).norm_apply (-(m : ZMod N))
    change ‖z‖ = 1 at hn; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  intro h0; rw [hz2] at h0
  have h1z : 1 + s * z = 0 :=
    (mul_eq_zero.mp (by linear_combination h0 : z * (1 + s * z) = 0)).resolve_left hz_ne
  apply case4_char_neg_two_m_ne_one hm2 hN; rw [hz2]
  rcases hs with rfl | rfl
  · rw [one_mul] at h1z; rw [eq_neg_of_add_eq_zero_right h1z]; ring
  · rw [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h1z; rw [← h1z, mul_one]

private lemma dft_comb4_at_m {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N) (hN : N = 4 * m - 2)
    (c₁ c₂ c₃ : ℂ) :
    𝓕 (extremalBasisVec N m 0 + c₁ • extremalBasisVec N m 1 +
      c₂ • extremalBasisVec N m 2 + c₃ • extremalBasisVec N m 3) (m : ZMod N) =
    𝓕 (psiFunc N m) (m : ZMod N) := by
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, dft_extremalBasisVec_at_self_of_pos (k := 1) hm le_rfl (by omega),
    dft_extremalBasisVec_at_self_of_pos (k := 2) hm (by omega) (by omega),
    dft_extremalBasisVec_at_self_of_pos (k := 3) hm (by omega) (by omega),
    extremalBasisVec_zero_eq N m]; ring

private lemma case4_eigenvector_unique {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2)
    {u : ZMod N → ℂ} (hu_mem : u ∈ restrictedDFTSubspace N m) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hu_sym : ∀ x, u (-x) = s * u x) {μ : ℂ} (hu_eig : 𝓕 u = μ • u)
    (hu_m : u (m : ZMod N) = 0) : u = 0 := by
  have hm : 2 * m + 1 ≤ N := by omega
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  obtain ⟨c, hc⟩ := mem_restrictedDFTSubspace_repr_sum (d := 4) (by omega) (by omega) hm hu_mem
  have hrefl_k := fun k (hk : k < 4) ↦
    reflectOp_extremalBasisVec (d := 4) (by omega) (by omega) (by omega) hm hk
  have hrefl_c : reflectOp N u = c 3 • extremalBasisVec N m 0 + c 2 • extremalBasisVec N m 1 +
      c 1 • extremalBasisVec N m 2 + c 0 • extremalBasisVec N m 3 := by
    rw [hc, Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
    rw [hrefl_k 0 (by omega), hrefl_k 1 (by omega), hrefl_k 2 (by omega), hrefl_k 3 (by omega)]
    ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hinj : ![c 3, c 2, c 1, c 0] = ![s * c 0, s * c 1, s * c 2, s * c 3] := by
    refine extremalBasisVec_coords_inj (d := 4) (by omega) (by omega) hm ?_
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have hsu : (s • u : ZMod N → ℂ) = (s * c 0) • extremalBasisVec N m 0 +
        (s * c 1) • extremalBasisVec N m 1 + (s * c 2) • extremalBasisVec N m 2 +
        (s * c 3) • extremalBasisVec N m 3 := by
      rw [hc, Fin.sum_univ_four]; ext x
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    simpa using hrefl_c.symm.trans ((by ext x; exact hu_sym x : reflectOp N u = s • u).trans hsu)
  have hc3 : c 3 = s * c 0 := by simpa using congrFun hinj 0
  have hc2 : c 2 = s * c 1 := by simpa using congrFun hinj 1
  have hc0_zero : c 0 = 0 := by
    have hev := congrFun hu_eig (m : ZMod N)
    rw [Pi.smul_apply, smul_eq_mul, hu_m, hc, Fin.sum_univ_four, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      dft_extremalBasisVec_at_self_of_pos (k := 1) hm le_rfl (by omega),
      dft_extremalBasisVec_at_self_of_pos (k := 2) hm (by omega) (by omega),
      dft_extremalBasisVec_at_self_of_pos (k := 3) hm (by omega) (by omega),
      extremalBasisVec_zero_eq N m] at hev
    refine (mul_eq_zero.mp (by linear_combination hev :
      c 0 * 𝓕 (psiFunc N m) (m : ZMod N) = 0)).resolve_right ?_
    rw [dft_psiFunc_at_self hm]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) (pow_ne_zero _ (by norm_num))
  have hc1_zero : c 1 = 0 := by
    have hev := congrFun hc (m : ZMod N)
    rw [hu_m, Fin.sum_univ_four, hc3, hc2, hc0_zero] at hev
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, extremalBasisVec_apply_eq, Nat.cast_one,
      one_mul, Nat.cast_ofNat] at hev
    have hprod : c 1 * (ZMod.stdAddChar (-(m : ZMod N)) +
        s * ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N)))) * psiFunc N m (m : ZMod N) = 0 := by
      linear_combination -hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (psiFunc_at_self_ne_zero hm))).resolve_right (case4Denom_ne_zero hm2 hN hs)
  rw [hc, Fin.sum_univ_four, hc3, hc2, hc0_zero, hc1_zero]; ext x; simp

private noncomputable def case4ParamFunc (N m : ℕ) [NeZero N] (s μ : ℂ) (x : ZMod N) : ℂ :=
  let den := ZMod.stdAddChar (-(m : ZMod N)) + s * ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N)))
  let c := (𝓕 (psiFunc N m) (m : ZMod N) / (μ * psiFunc N m (m : ZMod N)) -
    (1 + s * ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N))))) / den
  (1 + c * ZMod.stdAddChar (-x) + (s * c) * ZMod.stdAddChar (-((2 : ZMod N) * x)) +
    s * ZMod.stdAddChar (-((3 : ZMod N) * x))) * psiFunc N m x

private lemma case4_eigenfunc_of_sq {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2)
    {s : ℂ} (hs : s = 1 ∨ s = -1) {μ : ℂ} (hμ_sq : μ ^ 2 = s * (N : ℂ)) (hμ_ne : μ ≠ 0) :
    𝓕 (case4ParamFunc N m s μ) = μ • case4ParamFunc N m s μ := by
  have hm : 2 * m + 1 ≤ N := by omega
  set den := ZMod.stdAddChar (-(m : ZMod N)) + s * ZMod.stdAddChar (-((2 : ZMod N) * (m : ZMod N)))
  set c := (𝓕 (psiFunc N m) (m : ZMod N) / (μ * psiFunc N m (m : ZMod N)) -
    (1 + s * ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N))))) / den
  have hf_comb : case4ParamFunc N m s μ = extremalBasisVec N m 0 + c • extremalBasisVec N m 1 +
      (s * c) • extremalBasisVec N m 2 + s • extremalBasisVec N m 3 := by
    ext x; simp [case4ParamFunc]; ring
  refine eigenfunc_of_dft_at_m (by rw [hf_comb]; exact case4_comb_mem hm hN _ _ _) hs
    (fun x ↦ ?_) hμ_sq ?_ (fun u hu hu_s hu_e ↦ case4_eigenvector_unique hm2 hN hu hs hu_s hu_e)
  · simp only [case4ParamFunc, neg_neg, mul_neg,
      psiFunc_neg_of_four_sub (d := 4) (by omega) (by omega) hN hm x,
      show (((4 - 1 : ℕ) : ZMod N)) = (3 : ZMod N) by norm_num]
    have h1 : ZMod.stdAddChar ((3 : ZMod N) * x) * ZMod.stdAddChar (-((3 : ZMod N) * x)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h2 : ZMod.stdAddChar x * ZMod.stdAddChar (-((3 : ZMod N) * x)) =
        ZMod.stdAddChar (-((2 : ZMod N) * x)) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have h4 : ZMod.stdAddChar ((2 : ZMod N) * x) * ZMod.stdAddChar (-((3 : ZMod N) * x)) =
        ZMod.stdAddChar (-x) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rcases hs with rfl | rfl
    · linear_combination (psiFunc N m x) * h1 + (c * psiFunc N m x) * h2 + (c * psiFunc N m x) * h4
    · linear_combination -(psiFunc N m x) * h1 + (c * psiFunc N m x) * h2 - (c * psiFunc N m x) * h4
  · rw [hf_comb, dft_comb4_at_m hm hN c (s * c) s, ← hf_comb]
    have hdiv : c * den = 𝓕 (psiFunc N m) (m : ZMod N) / (μ * psiFunc N m (m : ZMod N)) -
        (1 + s * ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N)))) :=
      div_mul_cancel₀ _ (case4Denom_ne_zero hm2 hN hs)
    have h1 : 𝓕 (psiFunc N m) (m : ZMod N) =
        μ * ((1 + c * den + s * ZMod.stdAddChar (-((3 : ZMod N) * (m : ZMod N)))) *
          psiFunc N m (m : ZMod N)) := by
      calc 𝓕 (psiFunc N m) (m : ZMod N)
        _ = μ * ((𝓕 (psiFunc N m) (m : ZMod N) / (μ * psiFunc N m (m : ZMod N))) *
              psiFunc N m (m : ZMod N)) := by field_simp [hμ_ne, psiFunc_at_self_ne_zero hm]
        _ = _ := by congr 2; linear_combination -hdiv
    rw [h1]; dsimp only [case4ParamFunc]; ring

private lemma case4_eigenfunc_param {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2)
    {f : ZMod N → ℂ} {s μ : ℂ} (hf : f = case4ParamFunc N m s μ) (hs : s = 1 ∨ s = -1)
    (hμ_sq : μ ^ 2 = s * (N : ℂ)) (hμ_ne : μ ≠ 0) : 𝓕 f = μ • f := by
  rw [hf]; exact case4_eigenfunc_of_sq hm2 hN hs hμ_sq hμ_ne

/-- Section 5, Case 4 (`N = 4m - 2`, `m ≥ 2`): `case4EvenFuncPlus N m` has eigenvalue `√N`. -/
theorem case4EvenFuncPlus_eigenfunc {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) :
    𝓕 (case4EvenFuncPlus N m) = (Real.sqrt N : ℂ) • case4EvenFuncPlus N m :=
  case4_eigenfunc_param hm2 hN (by
    ext x; dsimp only [case4EvenFuncPlus, case4EvenFunc, case4EvenCoeffPlus, case4DenomEven,
      case4ParamFunc]; ring) (Or.inl rfl) (by rw [one_mul]; exact real_sqrt_nat_sq_cast N)
    (real_sqrt_nat_ne_zero (by omega))

theorem case4EvenFuncPlus_apply_m_ne_zero {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) :
    case4EvenFuncPlus N m (m : ZMod N) ≠ 0 := by
  have hm : 2 * m + 1 ≤ N := by omega
  have hev := congrFun (case4EvenFuncPlus_eigenfunc hm2 hN) (m : ZMod N)
  have hcomb : case4EvenFuncPlus N m = extremalBasisVec N m 0 +
      case4EvenCoeffPlus N m • extremalBasisVec N m 1 +
      case4EvenCoeffPlus N m • extremalBasisVec N m 2 + (1 : ℂ) • extremalBasisVec N m 3 := by
    rw [show case4EvenFuncPlus N m = case4EvenFunc N m _ from rfl, case4EvenFunc_eq_linearComb]
    simp
  rw [hcomb, dft_comb4_at_m hm hN, ← hcomb, dft_psiFunc_at_self hm, Pi.smul_apply,
    smul_eq_mul] at hev
  intro h0; rw [h0, mul_zero] at hev
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) (pow_ne_zero _ (by norm_num)) hev

/-- Section 5, Case 4 (`N = 4m - 2`, `m ≥ 2`): `case4EvenFuncMinus N m` has eigenvalue `-√N`. -/
theorem case4EvenFuncMinus_eigenfunc {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) :
    𝓕 (case4EvenFuncMinus N m) = (-(Real.sqrt N : ℂ)) • case4EvenFuncMinus N m :=
  case4_eigenfunc_param hm2 hN (by
    ext x; dsimp only [case4EvenFuncMinus, case4EvenFunc, case4EvenCoeffMinus, case4DenomEven,
      case4ParamFunc]; ring) (Or.inl rfl) (by linear_combination real_sqrt_nat_sq_cast N)
    (neg_ne_zero.mpr (real_sqrt_nat_ne_zero (by omega)))

/-- Section 5, Case 4 (`N = 4m - 2`, `m ≥ 2`): `case4OddFuncPlus N m` has eigenvalue `i√N`. -/
theorem case4OddFuncPlus_eigenfunc {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) :
    𝓕 (case4OddFuncPlus N m) = (Complex.I * (Real.sqrt N : ℂ)) • case4OddFuncPlus N m :=
  case4_eigenfunc_param hm2 hN (by
    ext x; dsimp only [case4OddFuncPlus, case4OddFunc, case4OddCoeffPlus, case4DenomOdd,
      case4ParamFunc]; ring) (Or.inr rfl) (by rw [mul_pow, Complex.I_sq, real_sqrt_nat_sq_cast])
    (mul_ne_zero Complex.I_ne_zero (real_sqrt_nat_ne_zero (by omega)))

/-- Section 5, Case 4 (`N = 4m - 2`, `m ≥ 2`): `case4OddFuncMinus N m` has eigenvalue `-i√N`. -/
theorem case4OddFuncMinus_eigenfunc {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hN : N = 4 * m - 2) :
    𝓕 (case4OddFuncMinus N m) = (-Complex.I * (Real.sqrt N : ℂ)) • case4OddFuncMinus N m :=
  case4_eigenfunc_param hm2 hN (by
    ext x; dsimp only [case4OddFuncMinus, case4OddFunc, case4OddCoeffMinus, case4DenomOdd,
      case4ParamFunc]; ring) (Or.inr rfl)
    (by rw [mul_pow, neg_sq, Complex.I_sq, real_sqrt_nat_sq_cast])
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (real_sqrt_nat_ne_zero (by omega)))

end LowDimEigenfunctions

/-! ### Eigenvalue Multiplicities of `F_N|_{𝒞_a}` (Proposition 2.6 / Spectral Theorem (f)) -/

section Multiplicities

private lemma eigenspace_finrank_ge_one_of_exists {N a : ℕ} [NeZero N]
    {μ : ℂ} {f : ZMod N → ℂ} (hf_mem : f ∈ restrictedDFTSubspace N a)
    (hf_eig : 𝓕 f = μ • f) (hf_ne : f ≠ 0) :
    1 ≤ Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a) μ) := by
  have hv_mem : (⟨f, hf_mem⟩ : restrictedDFTSubspace N a) ∈
      Module.End.eigenspace (restrictedDFT N a) μ := by
    rw [Module.End.mem_eigenspace_iff]; ext x
    simpa [restrictedDFT_apply_coe] using congrFun hf_eig x
  have hv_ne : (⟨f, hf_mem⟩ : restrictedDFTSubspace N a) ≠ 0 :=
    fun h0 ↦ hf_ne (congrArg Subtype.val h0)
  have : Nontrivial (Module.End.eigenspace (restrictedDFT N a) μ) :=
    ⟨⟨⟨⟨f, hf_mem⟩, hv_mem⟩, 0, Subtype.coe_ne_coe.mp hv_ne⟩⟩
  exact Module.finrank_pos

private lemma extremalBasis_head_ne_zero {N m r : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hr : 0 < r) (hrN : r ≤ 4 * m + 2 - N) {g : ZMod N → ℂ}
    (hg : ∃ c : Fin r → ℂ, c ⟨0, hr⟩ ≠ 0 ∧ g = ∑ k : Fin r, c k • extremalBasisVec N m k.1) :
    g ≠ 0 := by
  obtain ⟨c, hc0, rfl⟩ := hg
  intro h0
  have hli := Fintype.linearIndependent_iff.mp
    (extremalBasisVec_linearIndependent hm (by omega : 0 < 4 * m + 2 - N))
  let emb : Fin r ↪ Fin (4 * m + 2 - N) :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let v : Fin (4 * m + 2 - N) → ℂ := fun i ↦ if hi : i.1 < r then c ⟨i.1, hi⟩ else 0
  have hsum : ∑ i : Fin (4 * m + 2 - N), v i • extremalBasisVec N m i.1 = 0 := by
    have hsub : ∑ k : Fin r, v (emb k) • extremalBasisVec N m (emb k).1 =
        ∑ i : Fin (4 * m + 2 - N), v i • extremalBasisVec N m i.1 := by
      refine (Finset.sum_map Finset.univ emb (fun i ↦ v i • extremalBasisVec N m i.1)).symm.trans ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hlt : ¬ i.1 < r := fun hlt ↦ hi (Finset.mem_map.mpr
        ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [v, hlt]
    have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        v (emb k) • extremalBasisVec N m (emb k).1 = c k • extremalBasisVec N m k.1 := fun k _ ↦ by
      change (if hi : k.1 < r then c ⟨k.1, hi⟩ else 0) • extremalBasisVec N m k.1 = _
      split_ifs with h
      · rfl
      · exact absurd k.2 h
    rw [← hsub, Finset.sum_congr rfl hcongr]; exact h0
  exact hc0 (by simpa [v, hr] using hli v hsum ⟨0, by omega⟩)

private lemma extremalBasis_comb3_ne_zero {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hr : 3 ≤ 4 * m + 2 - N) (c₁ c₂ : ℂ) :
    extremalBasisVec N m 0 + c₁ • extremalBasisVec N m 1 + c₂ • extremalBasisVec N m 2 ≠ 0 :=
  extremalBasis_head_ne_zero hm (by omega : 0 < 3) hr ⟨![1, c₁, c₂], by simp, by
    rw [Fin.sum_univ_three]; ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩

private lemma extremalBasis_comb4_ne_zero {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hr : 4 ≤ 4 * m + 2 - N) (c₁ c₂ c₃ : ℂ) :
    extremalBasisVec N m 0 + c₁ • extremalBasisVec N m 1 + c₂ • extremalBasisVec N m 2 +
      c₃ • extremalBasisVec N m 3 ≠ 0 :=
  extremalBasis_head_ne_zero hm (by omega : 0 < 4) hr ⟨![1, c₁, c₂, c₃], by simp, by
    rw [Fin.sum_univ_four]; ext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩

private lemma case4_odd_ne_zero {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hr : 4 ≤ 4 * m + 2 - N) (c : ℂ) : case4OddFunc N m c ≠ 0 := by
  rw [show case4OddFunc N m c = extremalBasisVec N m 0 + c • extremalBasisVec N m 1 +
      (-c) • extremalBasisVec N m 2 + (-1 : ℂ) • extremalBasisVec N m 3 by
    rw [case4OddFunc_eq_linearComb]; ext x; simp; ring]
  exact extremalBasis_comb4_ne_zero hm hr _ _ _

private lemma case4_even_ne_zero {N m : ℕ} [NeZero N] (hm : 2 * m + 1 ≤ N)
    (hr : 4 ≤ 4 * m + 2 - N) (c : ℂ) : case4EvenFunc N m c ≠ 0 := by
  rw [case4EvenFunc_eq_linearComb, ← one_smul ℂ (extremalBasisVec N m 3)]
  exact extremalBasis_comb4_ne_zero hm hr _ _ _

private lemma neg_I_cube_mul_sqrt (N : ℕ) :
    (-Complex.I) ^ 3 * (Real.sqrt N : ℂ) = Complex.I * (Real.sqrt N : ℂ) := by
  rw [show (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) by ring, neg_sq, Complex.I_sq]; ring

private lemma neg_I_sq_mul_sqrt (N : ℕ) :
    (-Complex.I) ^ 2 * (Real.sqrt N : ℂ) = -(Real.sqrt N : ℂ) := by rw [neg_sq, Complex.I_sq]; ring

private lemma eigenspace_ge_one_of_ne_at_m {N a m : ℕ} [NeZero N] {μ : ℂ} {f : ZMod N → ℂ}
    (hf_mem : f ∈ restrictedDFTSubspace N a) (hf_eig : 𝓕 f = μ • f)
    (hfm : f (m : ZMod N) ≠ 0) :
    1 ≤ Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a) μ) :=
  eigenspace_finrank_ge_one_of_exists hf_mem hf_eig (fun h0 ↦ hfm (congrFun h0 (m : ZMod N)))

private lemma restrictedDFT_base_lower {N m d : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd4 : d ≤ 4) (hN : N = 4 * m + 2 - d) (hm : 2 * m + 1 ≤ N) :
    (∀ j : Fin 4, (if (j : ℕ) < d then 1 else 0) ≤
      Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N m)
        ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ)))) ∧
    (∃ f ∈ restrictedDFTSubspace N m, 𝓕 f = (Real.sqrt N : ℂ) • f ∧ f (m : ZMod N) ≠ 0) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl
  · have hN1 : N = 4 * m + 1 := by omega
    have hmem0 : psiFunc N m ∈ restrictedDFTSubspace N m :=
      extremalBasisVec_zero_eq N m ▸ extremalBasisVec_mem_of_lt hm (by omega)
    refine ⟨fun j ↦ ?_, ⟨psiFunc N m, hmem0, case1_eigenfunc hm1 hN1, psiFunc_at_self_ne_zero hm⟩⟩
    fin_cases j
    · simpa using eigenspace_ge_one_of_ne_at_m hmem0 (case1_eigenfunc hm1 hN1)
        (psiFunc_at_self_ne_zero hm)
    all_goals simp
  · have hN2 : N = 4 * m := by omega
    have hne1 : case2OddFunc N m ≠ 0 := fun h0 ↦ by
      obtain ⟨P, hP, _, hm0⟩ := case2_eval_at_m hm1 hN2
      have h := congrFun h0 (m : ZMod N); rw [hm0] at h
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num [Real.sin_pi_div_four]) hP.ne') h
    refine ⟨fun j ↦ ?_, ⟨case2EvenFunc N m, case2EvenFunc_mem_restrictedDFTSubspace hm1 hN2,
      case2EvenFunc_eigenfunc hm1 hN2, case2EvenFunc_apply_m_ne_zero hm1 hN2⟩⟩
    fin_cases j
    · simpa using eigenspace_ge_one_of_ne_at_m (case2EvenFunc_mem_restrictedDFTSubspace hm1 hN2)
        (case2EvenFunc_eigenfunc hm1 hN2) (case2EvenFunc_apply_m_ne_zero hm1 hN2)
    · simpa using eigenspace_finrank_ge_one_of_exists
        (case2OddFunc_mem_restrictedDFTSubspace hm1 hN2) (case2OddFunc_eigenfunc hm1 hN2) hne1
    all_goals simp
  · have hN3 : N = 4 * m - 1 := by omega
    have hne1 : case3OddFunc N m ≠ 0 := fun h0 ↦ by
      obtain ⟨P, hP, hm0⟩ := case3Odd_eval_at_m hm1 hN3
      have h := congrFun h0 (m : ZMod N); rw [hm0] at h
      have hs : 0 < Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt : 2 * (m : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 * m < N by omega)
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
          ((div_lt_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos]))
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hs.ne' hP.ne') h
    have hne2 : case3EvenFuncMinus N m ≠ 0 := by
      rw [case3EvenFuncMinus_eq_linearComb, ← one_smul ℂ (extremalBasisVec N m 2)]
      exact extremalBasis_comb3_ne_zero hm (by omega) (case3EvenCoeffMinus N m) 1
    refine ⟨fun j ↦ ?_, ⟨case3EvenFuncPlus N m, case3EvenFuncPlus_mem_restrictedDFTSubspace hm1 hN3,
      case3EvenFuncPlus_eigenfunc hm1 hN3, case3EvenFuncPlus_apply_m_ne_zero hm1 hN3⟩⟩
    fin_cases j
    · simpa using eigenspace_ge_one_of_ne_at_m (case3EvenFuncPlus_mem_restrictedDFTSubspace hm1 hN3)
        (case3EvenFuncPlus_eigenfunc hm1 hN3) (case3EvenFuncPlus_apply_m_ne_zero hm1 hN3)
    · simpa using eigenspace_finrank_ge_one_of_exists
        (case3OddFunc_mem_restrictedDFTSubspace hm1 hN3) (case3OddFunc_eigenfunc hm1 hN3) hne1
    · simpa [neg_I_sq_mul_sqrt] using eigenspace_finrank_ge_one_of_exists
        (case3EvenFuncMinus_mem_restrictedDFTSubspace hm1 hN3)
        (case3EvenFuncMinus_eigenfunc hm1 hN3) hne2
    · simp
  · have hN4 : N = 4 * m - 2 := by omega
    have hm2 : 2 ≤ m := by omega
    refine ⟨fun j ↦ ?_, ⟨case4EvenFuncPlus N m, case4EvenFuncPlus_mem_restrictedDFTSubspace hm2 hN4,
      case4EvenFuncPlus_eigenfunc hm2 hN4, case4EvenFuncPlus_apply_m_ne_zero hm2 hN4⟩⟩
    fin_cases j
    · simpa using eigenspace_ge_one_of_ne_at_m (case4EvenFuncPlus_mem_restrictedDFTSubspace hm2 hN4)
        (case4EvenFuncPlus_eigenfunc hm2 hN4) (case4EvenFuncPlus_apply_m_ne_zero hm2 hN4)
    · simpa using eigenspace_finrank_ge_one_of_exists
        (case4OddFuncMinus_mem_restrictedDFTSubspace hm2 hN4)
        (case4OddFuncMinus_eigenfunc hm2 hN4) (case4_odd_ne_zero hm (by omega) _)
    · simpa [neg_I_sq_mul_sqrt] using eigenspace_finrank_ge_one_of_exists
        (case4EvenFuncMinus_mem_restrictedDFTSubspace hm2 hN4)
        (case4EvenFuncMinus_eigenfunc hm2 hN4) (case4_even_ne_zero hm (by omega) _)
    · simpa [neg_I_cube_mul_sqrt] using eigenspace_finrank_ge_one_of_exists
        (case4OddFuncPlus_mem_restrictedDFTSubspace hm2 hN4)
        (case4OddFuncPlus_eigenfunc hm2 hN4) (case4_odd_ne_zero hm (by omega) _)

private lemma restrictedDFT_step_lower {N a : ℕ} [NeZero N] (ha' : 2 * (a + 1) + 1 ≤ N)
    {f : ZMod N → ℂ} (hf_mem : f ∈ restrictedDFTSubspace N a)
    (hf_eig : 𝓕 f = (Real.sqrt N : ℂ) • f) (hf_a : f (a : ZMod N) ≠ 0) (j : Fin 4) :
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a)
      ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ))) + 1 ≤
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N (a + 1))
      ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ))) := by
  let lam : ℂ := Complex.I ^ (j : ℕ)
  have hlam4 : lam ^ 4 = 1 := by
    dsimp only [lam]; rw [← pow_mul, mul_comm (j : ℕ) 4, pow_mul, Complex.I_pow_four, one_pow]
  have hlam_inv : lam⁻¹ = (-Complex.I) ^ (j : ℕ) := by
    simp only [lam, ← inv_pow]; congr 1
    exact inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq)
  let fj := twistedShiftOp N lam f
  have hfj_mem : fj ∈ restrictedDFTSubspace N (a + 1) :=
    twistedShiftOp_mem_restrictedDFTSubspace hlam4 hf_mem
  have hfj_succ : fj ((a + 1 : ℕ) : ZMod N) ≠ 0 := by
    dsimp only [fj]; rw [twistedShiftOp_apply_succ (by omega) lam hf_mem.1]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero))) hf_a
  have hfj_not_mem : fj ∉ restrictedDFTSubspace N a := fun hmem ↦ by
    obtain ⟨k, hk_lo, hk_hi, hcast⟩ := by_contra fun hnot ↦ hfj_succ (hmem.1 _ hnot)
    rw [show ((a + 1 : ℕ) : ZMod N) = (((a + 1 : ℕ) : ℤ) : ZMod N) by simp,
      ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
    have heq := Int.eq_zero_of_abs_lt_dvd hcast (abs_lt.mpr ⟨by omega, by omega⟩); omega
  have hfj_eig : 𝓕 fj = ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ)) • fj := by
    simp only [fj]; rw [dft_twistedShiftOp hlam4 f, hf_eig, map_smul, smul_smul, hlam_inv]
  let ι := Submodule.inclusion (restrictedDFTSubspace_mono (N := N) (Nat.le_succ a))
  let E := fun b ↦ Module.End.eigenspace (restrictedDFT N b)
    ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ))
  have hmap_le : (E a).map ι ≤ E (a + 1) := by
    rintro _ ⟨v, hv, rfl⟩; rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hv
    rw [Module.End.mem_eigenspace_iff]; ext x
    simpa [ι, restrictedDFT_apply_coe] using congrArg (fun w : restrictedDFTSubspace N a ↦ w.1 x) hv
  have hvj_mem : (⟨fj, hfj_mem⟩ : restrictedDFTSubspace N (a + 1)) ∈ E (a + 1) := by
    rw [Module.End.mem_eigenspace_iff]; ext x
    simpa [restrictedDFT_apply_coe] using congrFun hfj_eig x
  have hvj_not_mem : (⟨fj, hfj_mem⟩ : restrictedDFTSubspace N (a + 1)) ∉ (E a).map ι := by
    rintro ⟨v, _, hv_eq⟩; have hval : v.1 = fj := congrArg Subtype.val hv_eq
    exact hfj_not_mem (hval ▸ v.2)
  change Module.finrank ℂ (E a) + 1 ≤ Module.finrank ℂ (E (a + 1))
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι
    (Submodule.inclusion_injective (restrictedDFTSubspace_mono (Nat.le_succ a))) (E a))]
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hmap_le fun h ↦ hvj_not_mem (h ▸ hvj_mem))

private lemma restrictedDFT_inductive_lower {N m d : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd4 : d ≤ 4) (hN : N = 4 * m + 2 - d) :
    ∀ k : ℕ, 2 * (m + k) + 1 ≤ N →
      (∀ j : Fin 4, k + (if (j : ℕ) < d then 1 else 0) ≤
        Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N (m + k))
          ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ)))) ∧
      (∃ f ∈ restrictedDFTSubspace N (m + k),
        𝓕 f = (Real.sqrt N : ℂ) • f ∧ f ((m + k : ℕ) : ZMod N) ≠ 0) := by
  intro k; induction k with
  | zero => intro hk; simpa using restrictedDFT_base_lower hm1 hd1 hd4 hN (by simpa using hk)
  | succ k ih =>
    intro hk'; obtain ⟨hmult, f, hf_mem, hf_eig, hf_a⟩ := ih (by omega)
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    refine ⟨fun j ↦ ?_, ⟨twistedShiftOp N 1 f,
      twistedShiftOp_mem_restrictedDFTSubspace (by norm_num) hf_mem, ?_, ?_⟩⟩
    · have := restrictedDFT_step_lower (a := m + k) (by omega) hf_mem hf_eig hf_a j
      have := hmult j; omega
    · rw [dft_twistedShiftOp (by norm_num) f, hf_eig, map_smul, inv_one, one_smul]
    · rw [twistedShiftOp_apply_succ (by omega) 1 hf_mem.1]; simpa using hf_a

private lemma neg_I_pow_mul_sqrt_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (fun j : Fin 4 ↦ (-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ)) := by
  intro j₁ j₂ h
  have hpow : (-Complex.I) ^ (j₁ : ℕ) = (-Complex.I) ^ (j₂ : ℕ) :=
    mul_right_cancel₀ (real_sqrt_nat_ne_zero hN) h
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl |
    exact absurd hpow (by norm_num [Complex.ext_iff, sq, pow_three, Complex.I_mul_I])

/-- **Proposition 2.6 / Spectral Theorem (f)** (`arXiv:2407.20379`): for `N = 4m + 2 - d` with
`1 ≤ m`, `1 ≤ d ≤ 4`, and `m ≤ a` (`2a + 1 ≤ N`), the eigenspace of `F_N|_{𝒞_a}` for
`μ_j = (-i)^j √N` (`j ∈ {0, 1, 2, 3}`) has dimension `a - m + 1` if `j < d` and `a - m`
otherwise. -/
theorem restrictedDFT_eigenspace_finrank {N m d a : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd4 : d ≤ 4) (hN : N = 4 * m + 2 - d) (hma : m ≤ a) (ha : 2 * a + 1 ≤ N) (j : Fin 4) :
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a)
      ((-Complex.I) ^ (j : ℕ) * (Real.sqrt N : ℂ))) =
    a - m + if (j : ℕ) < d then 1 else 0 := by
  let E : Fin 4 → Submodule ℂ (restrictedDFTSubspace N a) :=
    fun i ↦ Module.End.eigenspace (restrictedDFT N a) ((-Complex.I) ^ (i : ℕ) * (Real.sqrt N : ℂ))
  have hlower : ∀ i : Fin 4, a - m + (if (i : ℕ) < d then 1 else 0) ≤ Module.finrank ℂ (E i) := by
    intro i; obtain ⟨hmult, _⟩ := restrictedDFT_inductive_lower hm1 hd1 hd4 hN (a - m) (by omega)
    exact (hmult i).trans_eq (congrArg
      (fun b ↦ Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N b) _))
      (Nat.add_sub_of_le hma))
  have hindep : iSupIndep E := (Module.End.eigenspaces_iSupIndep (restrictedDFT N a)).comp
    (neg_I_pow_mul_sqrt_injective (by omega : 0 < N))
  have hfin_sup : ∀ s : Finset (Fin 4),
      ∑ i ∈ s, Module.finrank ℂ (E i) = Module.finrank ℂ (↥(s.sup E)) := by
    intro s; induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, finrank_bot, Finset.sum_empty]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sup_insert, ih]
      have hdisj : Disjoint (E i) (s.sup E) := by
        rw [Finset.sup_eq_iSup]; exact hindep.disjoint_biSup hi
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (E i) (s.sup E)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod; exact hmod.symm
  have hsum_le : ∑ i : Fin 4, Module.finrank ℂ (E i) ≤ 4 * a + 2 - N := by
    rw [hfin_sup Finset.univ, Finset.sup_univ_eq_iSup,
      ← finrank_restrictedDFTSubspace ha (by omega)]
    exact Submodule.finrank_le (iSup E)
  have hsum_lower : ∑ i : Fin 4, (a - m + if (i : ℕ) < d then 1 else 0) = 4 * a + 2 - N := by
    rw [Fin.sum_univ_four]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; dsimp
    split_ifs <;> omega
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hlower i).mp
    (le_antisymm (Finset.sum_le_sum fun i _ ↦ hlower i)
      (hsum_le.trans (le_of_eq hsum_lower.symm))) j (Finset.mem_univ j)).symm

/-- **Figure 1 eigenvalue multiplicity table** (`arXiv:2407.20379`, Proposition 2.6 /
Spectral Theorem (f)): explicit multiplicities of `√N`, `-i√N`, `-√N`, and `i√N` on `𝒞_a`
across the four residue classes `N = 4m + 2 - d` (`1 ≤ d ≤ 4`) for `a ≥ m`. -/
theorem restrictedDFT_figure1_multiplicities {N m d a : ℕ} [NeZero N] (hm1 : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd4 : d ≤ 4) (hN : N = 4 * m + 2 - d) (hma : m ≤ a) (ha : 2 * a + 1 ≤ N) :
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a) (Real.sqrt N : ℂ)) =
      a - m + (if 0 < d then 1 else 0) ∧
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a)
      (-Complex.I * (Real.sqrt N : ℂ))) = a - m + (if 1 < d then 1 else 0) ∧
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a)
      (-(Real.sqrt N : ℂ))) = a - m + (if 2 < d then 1 else 0) ∧
    Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a)
      (Complex.I * (Real.sqrt N : ℂ))) = a - m + (if 3 < d then 1 else 0) := by
  let f := fun z : ℂ ↦ Module.finrank ℂ (Module.End.eigenspace (restrictedDFT N a) z)
  have h := restrictedDFT_eigenspace_finrank hm1 hd1 hd4 hN hma ha
  exact ⟨(congrArg f (by simp)).trans (h 0), (congrArg f (by simp)).trans (h 1),
    (congrArg f (neg_I_sq_mul_sqrt N).symm).trans (h 2),
    (congrArg f (neg_I_cube_mul_sqrt N).symm).trans (h 3)⟩

end Multiplicities

end Papers.arxiv_2407_20379
