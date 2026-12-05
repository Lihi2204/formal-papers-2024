module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_19778.DeterminantAndWirtinger
public import Papers.arxiv_2412_19778.ExtrinsicSymmetries
public import Papers.arxiv_2412_19778.FermatHypersurfaces
public import Papers.arxiv_2412_19778.FubiniStudyPullback
public import Papers.arxiv_2412_19778.PseudoOriginMetrics

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact Flat Metric on the Equimodular Locus (Proposition 6.5)

Formalization of Proposition 6.5 (`\label{prop:equimodular}`, `body.tex:729-738`) of
Viktor Mirjanić and Challenger Mishra, *"Symbolic Approximations to Ricci-flat Metrics Via
Extrinsic Symmetries of Calabi-Yau Hypersurfaces"* (`arXiv:2412.19778v1`):

## Source correspondence (`arXiv:2412.19778v1`)

1. **Affine chart characterization of the equimodular locus** (`body.tex:729-730`):
   - `equimodular_chart_norm_eq_one`: every equimodular point `p` (`IsEquimodular p`) lies in the
     standard affine open `Z₀ ≠ 0` and has unit coordinate moduli `‖affineChart 0 p k‖ = 1`.
2. **Wirtinger Hessian on the equimodular locus** (`body.tex:731-738`):
   - `wirtHessian_eq_smul_rawFubiniStudyMatrix_of_extrinsic_sym`: assuming
     `ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ`, the invariant ambient smooth
     extension `φP` satisfies `wirtHessian (fun u ↦ φP ((affineChart 0).symm u)) z = c₀ • g_FS(z)`
     at every point `z` with `∀ k, ‖z k‖ = 1`.
3. **Pullback determinant, exact flat metric, and non-vacuity** (`\label{prop:equimodular}`):
   - `equimodular_pullback_fs_det`: at any equimodular point `z` on `fermatHypersurface (d + 1)`,
     `det(J g_FS^{(π)}(z) Jᴴ) = ((n + 1) π)^{-d}` (`n = d + 1`).
   - `equimodular_flat_metric`: assuming `ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ`,
     any positive-definite flat metric `g_fl = J (g_FS^{(π)}(z) + ∂∂̄ ψ(z)) Jᴴ` satisfying
     `det g_fl = κ / ‖∂Q_{d + 1}/∂Z_{d + 1}(1, z)‖²` (`0 < κ`) equals
     `((n + 1) π λ) • (J g_FS^{(π)}(z) Jᴴ)` with `λ = (κ / (n + 1)²)^{1 / d}`.
   - `equimodular_flat_metric_nonvacuous`: joint non-vacuity witness for all `1 ≤ d` using
     `φ = ambientGradNormSqRatio (fermatPoly (d + 1))` and an explicit `κ > 0`.
-/

public section
noncomputable section

open Filter Finset Function Matrix MvPolynomial Projectivization Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold
open scoped Matrix MatrixGroups Topology

namespace Papers.arxiv_2412_19778

/-! ### Part 1: Affine Chart Characterization of the Equimodular Locus -/

/-- Every point `p` on the equimodular locus (`IsEquimodular p`) lies in the standard affine
chart `Z₀ ≠ 0` and has unit coordinate moduli `‖affineChart 0 p k‖ = 1` for all `k`. -/
theorem equimodular_chart_norm_eq_one {n : ℕ} {p : ℙ ℂ (Fin (n + 1) → ℂ)}
    (hp : IsEquimodular p) :
    p ∈ Projectivization.affineOpen (0 : Fin (n + 1)) ∧
      ∀ k : Fin n, ‖Projectivization.affineChart (0 : Fin (n + 1)) p k‖ = 1 := by
  obtain ⟨_, Z, hZ, rfl, hnorm⟩ := hp
  have hz0 : Z 0 ≠ 0 := by
    intro h0; apply hZ; ext i
    exact norm_eq_zero.mp (by rw [hnorm i 0, h0, norm_zero])
  refine ⟨(Projectivization.mk_mem_affineOpen_iff 0 Z hZ).mpr hz0, fun k ↦ ?_⟩
  rw [Projectivization.affineChart_mk 0 Z hZ, norm_div, hnorm _ 0,
    div_self (norm_ne_zero_iff.mpr hz0)]

/-! ### Part 2: Real Hessian Symmetry & Logarithmic Wirtinger Chain Rule -/

private def hessReal {n : ℕ} (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (a b : Fin n) : ℝ :=
  realPartDeriv (fun x ↦ realPartDeriv g x a) y b

private lemma secondFDeriv_comp_clm_zero {m n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (T : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (u v : Fin m) :
    hessReal (g ∘ T) 0 u v =
      ∑ a : Fin n, ∑ b : Fin n,
        (T (Pi.single u 1) a) * (T (Pi.single v 1) b) * hessReal g 0 a b := by
  have hg1 : ∀ y, DifferentiableAt ℝ g y :=
    fun y ↦ (hg.contDiffAt (x := y)).differentiableAt (by simp)
  have hT_diff : ∀ x, DifferentiableAt ℝ T x := fun x ↦ T.differentiableAt
  have hfirst (x : Fin m → ℝ) :
      realPartDeriv (g ∘ T) x u =
        ∑ a : Fin n, (T (Pi.single u 1) a) * realPartDeriv g (T x) a := by
    rw [realPartDeriv_def, fderiv_comp x (hg1 (T x)) (hT_diff x), ContinuousLinearMap.comp_apply,
      T.hasFDerivAt.fderiv]
    have hdecomp :
        T (Pi.single u 1) = ∑ a : Fin n, (T (Pi.single u 1) a) • Pi.single a (1 : ℝ) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro a _ hak; simp [Pi.single_eq_of_ne hak.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← realPartDeriv_def]
  have hfun : (fun x ↦ realPartDeriv (g ∘ T) x u) =
      fun x ↦ ∑ a : Fin n, (T (Pi.single u 1) a) * realPartDeriv g (T x) a :=
    funext hfirst
  have hg_part (a : Fin n) : DifferentiableAt ℝ (fun y ↦ realPartDeriv g y a) (T 0) :=
    (contDiffAt_realPartDeriv (k := 1) (hg.contDiffAt (x := T 0)) a).differentiableAt (by simp)
  have hterm_fderiv (a : Fin n) :
      HasFDerivAt (fun x ↦ (T (Pi.single u 1) a) * realPartDeriv g (T x) a)
        ((T (Pi.single u 1) a) • ((fderiv ℝ (fun y ↦ realPartDeriv g y a) (T 0)).comp T)) 0 :=
    ((hg_part a).hasFDerivAt.comp 0 T.hasFDerivAt).const_mul (T (Pi.single u 1) a)
  have hsum_fderiv := HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ hterm_fderiv a
  have hsum_eq : (fun x ↦ ∑ a : Fin n, (T (Pi.single u 1) a) * realPartDeriv g (T x) a) =
      ∑ a : Fin n, fun x ↦ (T (Pi.single u 1) a) * realPartDeriv g (T x) a := by
    ext x; simp
  rw [hessReal, hfun, realPartDeriv_def, hsum_eq, hsum_fderiv.fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdecomp_v :
      T (Pi.single v 1) = ∑ b : Fin n, (T (Pi.single v 1) b) • Pi.single b (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Pi.single_eq_of_ne hbk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hdecomp_v]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← realPartDeriv_def]
  change _ * (_ * hessReal g 0 a b) = _
  ring

private lemma hessReal_eq_const_diag_offDiag {n : ℕ} (hn : 2 ≤ n) {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hperm : ∀ (τ : Equiv.Perm (Fin n)) (t : Fin n → ℝ), g (t ∘ τ) = g t)
    (hswap : ∀ s : ℝ, g (Pi.single ⟨0, by omega⟩ s) = g (fun _ ↦ -s)) :
    ∃ h01 : ℝ, ∀ a b : Fin n, hessReal g 0 a b = if a = b then -(n : ℝ) * h01 else h01 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01_ne : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have hperm_hess (τ : Equiv.Perm (Fin n)) (a b : Fin n) :
      hessReal g 0 (τ.symm a) (τ.symm b) = hessReal g 0 a b := by
    let T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun k : Fin n ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (τ k)
    have hcomp : g ∘ T = g := funext fun t ↦ hperm τ t
    have h_eq := secondFDeriv_comp_clm_zero hg T a b
    rw [hcomp] at h_eq
    have hT_single (u c : Fin n) : T (Pi.single u 1) c = if c = τ.symm u then 1 else 0 := by
      simp only [T, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      by_cases hc : c = τ.symm u
      · subst hc; simp
      · have hne : τ c ≠ u := fun h ↦ hc (τ.symm_apply_eq.mpr h.symm).symm
        simp [hc, Pi.single_eq_of_ne hne]
    rw [Finset.sum_eq_single (τ.symm a)] at h_eq
    · rw [Finset.sum_eq_single (τ.symm b)] at h_eq
      · simpa [hT_single] using h_eq.symm
      · intro c _ hc; simp [hT_single b c, hc]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [hT_single a c, hc]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hdiag : ∀ a : Fin n, hessReal g 0 a a = hessReal g 0 i0 i0 := by
    intro a
    have h := hperm_hess (Equiv.swap i0 a) i0 i0
    simpa using h
  have hoff : ∀ a b : Fin n, a ≠ b → hessReal g 0 a b = hessReal g 0 i0 i1 := by
    intro a b hab
    let τ1 : Equiv.Perm (Fin n) := Equiv.swap i0 a
    have h1 := hperm_hess τ1 i0 (τ1 b)
    have hτ1_i0 : τ1.symm i0 = a := by simp [τ1]
    have hτ1_b : τ1.symm (τ1 b) = b := Equiv.symm_apply_apply τ1 b
    rw [hτ1_i0, hτ1_b] at h1
    have hb' : τ1 b ≠ i0 := by
      intro heq
      have : b = τ1.symm i0 := by rw [← Equiv.symm_apply_apply τ1 b, heq]
      rw [hτ1_i0] at this
      exact hab this.symm
    let τ2 : Equiv.Perm (Fin n) := Equiv.swap i1 (τ1 b)
    have h2 := hperm_hess τ2 i0 i1
    have hτ2_i0 : τ2.symm i0 = i0 := by
      simp only [τ2, Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne h01_ne hb'.symm
    have hτ2_i1 : τ2.symm i1 = τ1 b := by simp [τ2]
    rw [hτ2_i0, hτ2_i1] at h2
    exact h1.trans h2
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let T1 : (Fin 1 → ℝ) →L[ℝ] (Fin n → ℝ) := p0.smulRight (Pi.single i0 (1 : ℝ))
  let T2 : (Fin 1 → ℝ) →L[ℝ] (Fin n → ℝ) := p0.smulRight (fun _ : Fin n ↦ (-1 : ℝ))
  have hcomp_eq : g ∘ T1 = g ∘ T2 := by
    ext s
    have h1 : T1 s = Pi.single i0 (s 0) := by
      ext k; simp only [T1, p0, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i0
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have h2 : T2 s = fun _ ↦ -(s 0) := by
      ext k; simp [T2, p0]
    dsimp only [Function.comp_apply]
    rw [h1, h2]
    exact hswap (s 0)
  have hT1_1 : T1 (Pi.single 0 1) = Pi.single i0 1 := by
    ext k; simp [T1, p0]
  have hT2_1 : T2 (Pi.single 0 1) = fun _ ↦ -1 := by
    ext k; simp [T2, p0]
  have hsec := congrFun (congrFun (congrArg (fun f ↦ hessReal f 0) hcomp_eq) 0) 0
  rw [secondFDeriv_comp_clm_zero hg T1 0 0, secondFDeriv_comp_clm_zero hg T2 0 0,
    hT1_1, hT2_1] at hsec
  rw [Finset.sum_eq_single i0] at hsec
  · rw [Finset.sum_eq_single i0] at hsec
    · simp only [Pi.single_eq_same, one_mul] at hsec
      have hrhs : ∑ a : Fin n, ∑ b : Fin n, (-1 : ℝ) * (-1) * hessReal g 0 a b =
          (n : ℝ) * (hessReal g 0 i0 i0 + ((n - 1 : ℕ) : ℝ) * hessReal g 0 i0 i1) := by
        have hrow (a : Fin n) :
            ∑ b : Fin n, (-1 : ℝ) * (-1) * hessReal g 0 a b =
              hessReal g 0 i0 i0 + ((n - 1 : ℕ) : ℝ) * hessReal g 0 i0 i1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a]
          have herase : ∑ b ∈ Finset.univ.erase a, (-1 : ℝ) * (-1) * hessReal g 0 a b =
              ∑ _ ∈ Finset.univ.erase a, hessReal g 0 i0 i1 := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
            rw [hoff a b hba]; ring
          rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_fin, nsmul_eq_mul]
          ring
        simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hrhs] at hsec
      have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      rw [hn_cast] at hsec
      have hfac : ((n : ℝ) - 1) * (hessReal g 0 i0 i0 + (n : ℝ) * hessReal g 0 i0 i1) = 0 := by
        linear_combination -hsec
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hsum0 : hessReal g 0 i0 i0 + (n : ℝ) * hessReal g 0 i0 i1 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left hn1_ne
      refine ⟨hessReal g 0 i0 i1, fun a b ↦ ?_⟩
      split_ifs with hab
      · subst hab; rw [hdiag a]; linarith
      · exact hoff a b hab
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hb; exact absurd (Finset.mem_univ i0) hb
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Pi.single_eq_of_ne ha]
  · intro ha; exact absurd (Finset.mem_univ i0) ha

private lemma contDiff_norm_sq_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2) := by
  have heq : (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2) =
      fun w ↦ (Complex.reCLM (w i)) ^ 2 + (Complex.imCLM (w i)) ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  have hp : ContDiff ℝ ∞ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i) :=
    ContinuousLinearMap.contDiff _
  exact ((Complex.reCLM.contDiff.comp hp).pow 2).add ((Complex.imCLM.contDiff.comp hp).pow 2)

private lemma hasFDerivAt_norm_sq_coord {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2)
      ((2 * (z i).re) • (Complex.reCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i)) +
        (2 * (z i).im) • (Complex.imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i))) z := by
  have heq : (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2) =
      fun w ↦ (Complex.reCLM (w i)) ^ 2 + (Complex.imCLM (w i)) ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  let p_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i
  have hre : HasFDerivAt (fun w : Fin n → ℂ ↦ Complex.reCLM (w i)) (Complex.reCLM.comp p_i) z :=
    Complex.reCLM.hasFDerivAt.comp z p_i.hasFDerivAt
  have him : HasFDerivAt (fun w : Fin n → ℂ ↦ Complex.imCLM (w i)) (Complex.imCLM.comp p_i) z :=
    Complex.imCLM.hasFDerivAt.comp z p_i.hasFDerivAt
  convert (hre.pow 2).add (him.pow 2) using 1
  ext v
  dsimp only [p_i]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_log_norm_sq_coord {n : ℕ} {w : Fin n → ℂ} (hw : ∀ k, w k ≠ 0)
    (k : Fin n) :
    HasFDerivAt (fun u : Fin n → ℂ ↦ Real.log (‖u k‖ ^ 2))
      ((‖w k‖ ^ 2)⁻¹ • ((2 * (w k).re) • (Complex.reCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)) +
        (2 * (w k).im) • (Complex.imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)))) w := by
  have hpos : 0 < ‖w k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw k))
  exact (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt w (hasFDerivAt_norm_sq_coord w k)

private lemma wirtDel_log_norm_sq_coord {n : ℕ} {w : Fin n → ℂ} (hw : ∀ k, w k ≠ 0)
    (k a : Fin n) :
    TauCeti.wirtDel (fun u : Fin n → ℂ ↦ (Real.log (‖u k‖ ^ 2) : ℂ)) w a =
      if a = k then (w k)⁻¹ else 0 := by
  have hd := hasFDerivAt_log_norm_sq_coord hw k
  rw [TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hd.differentiableAt,
    TauCeti.fderiv_ofReal_apply hd.differentiableAt, hd.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases hak : a = k
  · subst hak
    simp only [↓reduceIte, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]
    have hnorm : ((‖w a‖ ^ 2 : ℝ) : ℂ) = w a * star (w a) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hstar : ((w a).re : ℂ) - Complex.I * ((w a).im : ℂ) = star (w a) := by
      apply Complex.ext <;> simp
    have hcalc : (2 : ℂ)⁻¹ * ((((‖w a‖ ^ 2)⁻¹ * (2 * (w a).re) : ℝ) : ℂ) -
        Complex.I * (((‖w a‖ ^ 2)⁻¹ * (2 * (w a).im) : ℝ) : ℂ)) =
        ((‖w a‖ ^ 2 : ℝ) : ℂ)⁻¹ * (((w a).re : ℂ) - Complex.I * ((w a).im : ℂ)) := by
      push_cast; ring
    rw [hcalc, hnorm, hstar, mul_inv, mul_assoc,
      inv_mul_cancel₀ (star_ne_zero.mpr (hw a)), mul_one]
  · simp [hak, Ne.symm hak]

private lemma wirtDelBar_log_norm_sq_coord {n : ℕ} {w : Fin n → ℂ} (hw : ∀ k, w k ≠ 0)
    (k b : Fin n) :
    TauCeti.wirtDelBar (fun u : Fin n → ℂ ↦ (Real.log (‖u k‖ ^ 2) : ℂ)) w b =
      if b = k then (star (w k))⁻¹ else 0 := by
  have hd := hasFDerivAt_log_norm_sq_coord hw k
  rw [TauCeti.wirtDelBar_def, TauCeti.fderiv_ofReal_apply hd.differentiableAt,
    TauCeti.fderiv_ofReal_apply hd.differentiableAt, hd.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases hbk : b = k
  · subst hbk
    simp only [↓reduceIte, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]
    have hnorm : ((‖w b‖ ^ 2 : ℝ) : ℂ) = w b * star (w b) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hw_eq : ((w b).re : ℂ) + Complex.I * ((w b).im : ℂ) = w b := by
      apply Complex.ext <;> simp
    have hcalc : (2 : ℂ)⁻¹ * ((((‖w b‖ ^ 2)⁻¹ * (2 * (w b).re) : ℝ) : ℂ) +
        Complex.I * (((‖w b‖ ^ 2)⁻¹ * (2 * (w b).im) : ℝ) : ℂ)) =
        ((‖w b‖ ^ 2 : ℝ) : ℂ)⁻¹ * (((w b).re : ℂ) + Complex.I * ((w b).im : ℂ)) := by
      push_cast; ring
    rw [hcalc, hnorm, hw_eq, mul_inv, mul_comm (w b)⁻¹, mul_assoc,
      inv_mul_cancel₀ (hw b), mul_one]
  · simp [hbk, Ne.symm hbk]

private lemma wirtDelBar_wirtDel_log_norm_sq_coord {n : ℕ} {z : Fin n → ℂ} (hz : ∀ k, z k ≠ 0)
    (k a b : Fin n) :
    TauCeti.wirtDelBar
        (fun w : Fin n → ℂ ↦ TauCeti.wirtDel (fun u ↦ (Real.log (‖u k‖ ^ 2) : ℂ)) w a) z b = 0 := by
  let U : Set (Fin n → ℂ) := ⋂ j : Fin n, (fun w : Fin n → ℂ ↦ w j) ⁻¹' {0}ᶜ
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦ isOpen_compl_singleton.preimage (continuous_apply j)
  have hz_mem : z ∈ U := Set.mem_iInter.mpr fun j ↦ Set.mem_compl_singleton_iff.mpr (hz j)
  have hev : (fun w : Fin n → ℂ ↦
        TauCeti.wirtDel (fun u ↦ (Real.log (‖u k‖ ^ 2) : ℂ)) w a) =ᶠ[nhds z]
      fun w ↦ if a = k then (w k)⁻¹ else 0 := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz_mem) fun w hw ↦ ?_
    have hw' : ∀ j, w j ≠ 0 := fun j ↦ Set.mem_compl_singleton_iff.mp (Set.mem_iInter.mp hw j)
    exact wirtDel_log_norm_sq_coord hw' k a
  rw [TauCeti.wirtDelBar_congr_of_eventuallyEq hev b]
  by_cases hak : a = k
  · subst hak
    simp only [↓reduceIte]
    have hd : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ (w a)⁻¹) z :=
      ((differentiableAt_pi.mp differentiableAt_id) a).inv (hz a)
    exact wirtDelBar_eq_zero_of_differentiableAt hd b
  · simp only [hak, ↓reduceIte]
    exact wirtDelBar_eq_zero_of_differentiableAt (differentiableAt_const (0 : ℂ)) b

/-! ### Part 3: Wirtinger Hessian & Exact Flat Metric on the Equimodular Locus -/

private lemma wirtHessian_of_toric_perm_inv_eq {d : ℕ} (hd : 1 ≤ d)
    (φP : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯)
    (htoric : ∀ (θ : Fin (d + 2) → ℝ) (p : ℙ ℂ (Fin (d + 2) → ℂ)),
      φP (TauCeti.unitaryBiholomorph (d + 1) (toricUnitary θ) p) = φP p)
    (hperm_P : ∀ (σ : Equiv.Perm (Fin (d + 2))) (p : ℙ ℂ (Fin (d + 2) → ℂ)),
      φP (TauCeti.unitaryBiholomorph (d + 1) (permUnitary σ) p) = φP p) :
    let ψ : (Fin (d + 1) → ℂ) → ℝ :=
      fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)
    let g : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ ψ (fun k ↦ (Real.exp (x k / 2) : ℂ))
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let c₀ : ℝ := ((d + 1 + 1 : ℕ) : ℝ) ^ 2 / ((d + 1 : ℕ) : ℝ) * hessReal g 0 i0 i0
    ∀ z : Fin (d + 1) → ℂ, (∀ k : Fin (d + 1), ‖z k‖ = 1) →
      wirtHessian ψ z = (c₀ : ℂ) • rawFubiniStudyMatrix z := by
  intro ψ g i0 c₀
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contMDiff_iff_contDiff.mp
      (φP.contMDiff.comp (TauCeti.contMDiff_affineChart_symm_real (0 : Fin (d + 2)) ∞))
  have hg_cd : ContDiff ℝ 2 g := by
    have hexp : ContDiff ℝ ∞ (fun x : Fin (d + 1) → ℝ ↦
        fun k : Fin (d + 1) ↦ (Real.exp (x k / 2) : ℂ)) :=
      contDiff_pi.mpr fun k ↦
        Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) k).div_const 2))
    exact (hψ_cd.comp hexp).of_le (by simp)
  have hψ_log (u : Fin (d + 1) → ℂ) (hu : ∀ k, u k ≠ 0) :
      ψ u = g (fun k ↦ Real.log (‖u k‖ ^ 2)) := by
    let r_vec : Fin (d + 1) → ℂ := fun k ↦ (‖u k‖ : ℂ)
    have hr_eq : (fun k : Fin (d + 1) ↦ (Real.exp (Real.log (‖u k‖ ^ 2) / 2) : ℂ)) = r_vec := by
      ext k
      have hk_pos : 0 < ‖u k‖ := norm_pos_iff.mpr (hu k)
      have hlog : Real.log (‖u k‖ ^ 2) / 2 = Real.log ‖u k‖ := by
        rw [Real.log_pow]; ring
      rw [hlog, Real.exp_log hk_pos]
    let θ : Fin (d + 2) → ℝ := Fin.cases 0 (fun k ↦ Complex.arg (u k))
    have hvec : (toricUnitary θ).1 *ᵥ Fin.insertNth 0 1 r_vec = Fin.insertNth 0 1 u := by
      ext i
      rw [toricUnitary_mulVec]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [θ]
      · simp only [θ, Fin.cases_succ, Fin.insertNth_zero, Fin.cons_succ, cast_eq, r_vec]
        rw [mul_comm Complex.I, mul_comm, Complex.norm_mul_exp_arg_mul_I]
    have htor := htoric θ ((Projectivization.affineChart (0 : Fin (d + 2))).symm r_vec)
    dsimp only [g, ψ]
    rw [hr_eq, ← htor, Projectivization.affineChart_symm_apply,
      Projectivization.affineChart_symm_apply, TauCeti.unitaryBiholomorph_mk]
    congr 2
    exact hvec.symm
  have hg_perm : ∀ (τ : Equiv.Perm (Fin (d + 1))) (t : Fin (d + 1) → ℝ), g (t ∘ τ) = g t := by
    intro τ t
    let v : Fin (d + 1) → ℂ := fun k ↦ (Real.exp (t k / 2) : ℂ)
    let σ : Equiv.Perm (Fin (d + 2)) :=
      { toFun := Fin.cases 0 (fun k ↦ (τ.symm k).succ)
        invFun := Fin.cases 0 (fun k ↦ (τ k).succ)
        left_inv := Fin.cases rfl (fun k ↦ by simp)
        right_inv := Fin.cases rfl (fun k ↦ by simp) }
    have hvec : (permUnitary σ).1 *ᵥ Fin.insertNth 0 1 v = Fin.insertNth 0 1 (v ∘ τ) := by
      ext i
      rw [permUnitary_mulVec, Function.comp_apply]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [σ]
      · simp [σ]
    have hp := hperm_P σ ((Projectivization.affineChart (0 : Fin (d + 2))).symm v)
    change ψ (v ∘ τ) = ψ v
    dsimp only [ψ]
    rw [← hp, Projectivization.affineChart_symm_apply, Projectivization.affineChart_symm_apply,
      TauCeti.unitaryBiholomorph_mk]
    congr 2
    exact hvec.symm
  have hg_swap : ∀ s : ℝ, g (Pi.single ⟨0, by omega⟩ s) = g (fun _ ↦ -s) := by
    intro s
    let j0 : Fin (d + 2) := 0
    let j1 : Fin (d + 2) := i0.succ
    let v1 : Fin (d + 1) → ℂ := fun k ↦ (Real.exp (Pi.single (M := fun _ ↦ ℝ) i0 s k / 2) : ℂ)
    let v2 : Fin (d + 1) → ℂ := fun _ ↦ (Real.exp ((-s) / 2) : ℂ)
    let a : ℂˣ := Units.mk0 (Real.exp (-s / 2) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    have hvec :
        a • ((permUnitary (Equiv.swap j0 j1)).1 *ᵥ Fin.insertNth 0 1 v1) =
          Fin.insertNth 0 1 v2 := by
      ext m
      rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, permUnitary_mulVec, Function.comp_apply,
        Equiv.symm_swap]
      refine Fin.cases ?_ (fun k ↦ ?_) m
      · have hsw : Equiv.swap j0 j1 0 = j1 := Equiv.swap_apply_left j0 j1
        rw [hsw]
        simp only [j1, Fin.insertNth_zero, Fin.cons_succ, Fin.cons_zero, cast_eq, v1, a,
          Units.val_mk0, Pi.single_eq_same, ← Complex.ofReal_mul, ← Real.exp_add]
        have hzero : -s / 2 + s / 2 = 0 := by ring
        rw [hzero, Real.exp_zero, Complex.ofReal_one]
      · by_cases hki : k = i0
        · subst hki
          have hsw : Equiv.swap j0 j1 i0.succ = j0 := Equiv.swap_apply_right j0 j1
          rw [hsw]
          simp [j0, v2, a, neg_div]
        · have hk0 : k.succ ≠ j0 := Fin.succ_ne_zero k
          have hk1 : k.succ ≠ j1 := fun h ↦ hki (Fin.succ_injective _ h)
          rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
          simp [v1, v2, a, Pi.single_eq_of_ne hki, neg_div]
    have hmk : Projectivization.mk ℂ
        ((permUnitary (Equiv.swap j0 j1)).1 *ᵥ Fin.insertNth 0 1 v1)
        (by
          have hinj :=
            (Matrix.UnitaryGroup.toLinearEquiv (permUnitary (Equiv.swap j0 j1))).injective
          intro h0
          exact Fin.insertNth_one_ne_zero 0 v1
            (hinj (by simpa [Matrix.UnitaryGroup.toLinearEquiv_apply] using h0))) =
        Projectivization.mk ℂ (Fin.insertNth 0 1 v2) (Fin.insertNth_one_ne_zero 0 v2) :=
      ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a, hvec⟩).symm
    have hp := hperm_P (Equiv.swap j0 j1) ((Projectivization.affineChart (0 : Fin (d + 2))).symm v1)
    change ψ v1 = ψ v2
    dsimp only [ψ]
    rw [← hp, Projectivization.affineChart_symm_apply, Projectivization.affineChart_symm_apply,
      TauCeti.unitaryBiholomorph_mk, hmk]
  obtain ⟨h01, hh_form⟩ :=
    hessReal_eq_const_diag_offDiag (by omega : 2 ≤ d + 1) hg_cd hg_perm hg_swap
  have hc₀_eq : -((d + 1 + 1 : ℕ) : ℝ) ^ 2 * h01 = c₀ := by
    have hdiag0 := hh_form i0 i0
    simp only [↓reduceIte] at hdiag0
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c₀]
    rw [hdiag0]
    field_simp [hd1_ne]
  intro z hz
  have hz_ne : ∀ k : Fin (d + 1), z k ≠ 0 :=
    fun k ↦ norm_ne_zero_iff.mp (by rw [hz k]; exact one_ne_zero)
  let U : Set (Fin (d + 1) → ℂ) := ⋂ k : Fin (d + 1), (fun w : Fin (d + 1) → ℂ ↦ w k) ⁻¹' {0}ᶜ
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun k ↦ isOpen_compl_singleton.preimage (continuous_apply k)
  have hz_mem : z ∈ U := Set.mem_iInter.mpr fun k ↦ Set.mem_compl_singleton_iff.mpr (hz_ne k)
  let f : (Fin (d + 1) → ℂ) → (Fin (d + 1) → ℝ) := fun w k ↦ Real.log (‖w k‖ ^ 2)
  have hfz : f z = 0 := by
    ext k; simp [f, hz k]
  have hf_cd : ContDiffAt ℝ 2 f z :=
    contDiffAt_pi.mpr fun k ↦
      ((Real.contDiffAt_log.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hz_ne k))).ne').comp z
        (contDiff_norm_sq_coord k).contDiffAt).of_le (by simp)
  have hg_cd_fz : ContDiffAt ℝ 2 g (f z) := hg_cd.contDiffAt
  have hev_ψ : (fun u ↦ (ψ u : ℂ)) =ᶠ[nhds z] fun u ↦ (g (f u) : ℂ) := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz_mem) fun u hu ↦ ?_
    have hu' : ∀ k, u k ≠ 0 := fun k ↦ Set.mem_compl_singleton_iff.mp (Set.mem_iInter.mp hu k)
    exact congrArg Complex.ofReal (hψ_log u hu')
  have hev_del (a : Fin (d + 1)) :
      (fun w ↦ TauCeti.wirtDel (fun u ↦ (ψ u : ℂ)) w a) =ᶠ[nhds z]
        fun w ↦ TauCeti.wirtDel (fun u ↦ (g (f u) : ℂ)) w a := by
    filter_upwards [hev_ψ.eventuallyEq_nhds] with w hw
    exact TauCeti.wirtDel_congr_of_eventuallyEq hw a
  have hr2 : TauCeti.fsR2 z = ((d + 1 + 1 : ℕ) : ℝ) := by
    rw [TauCeti.fsR2_def]
    simp only [hz, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [← hc₀_eq]
  ext a b
  rw [wirtHessian_apply, TauCeti.wirtDelBar_congr_of_eventuallyEq (hev_del a) b,
    wirtDelBar_wirtDel_comp_ofReal hf_cd hg_cd_fz a b]
  have hsum2 : ∑ k : Fin (d + 1),
      (realPartDeriv g (f z) k : ℂ) *
        TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (f u k : ℂ)) w a) z b = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [wirtDelBar_wirtDel_log_norm_sq_coord hz_ne k a b, mul_zero]
  rw [hsum2, add_zero, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [hfz]
      change (hessReal g 0 a b : ℂ) * _ * _ = _
      rw [hh_form a b, wirtDel_log_norm_sq_coord hz_ne a a,
        wirtDelBar_log_norm_sq_coord hz_ne b b]
      simp only [↓reduceIte, Matrix.smul_apply, rawFubiniStudyMatrix_apply, hr2, smul_eq_mul]
      have hza_inv : (z a)⁻¹ = star (z a) := by
        have h1 : z a * star (z a) = 1 := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz a]
          norm_num
        exact inv_eq_of_mul_eq_one_right h1
      have hzb_inv : (star (z b))⁻¹ = z b := by
        have h1 : star (z b) * z b = 1 := by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz b]
          norm_num
        exact inv_eq_of_mul_eq_one_right h1
      rw [hza_inv, hzb_inv]
      have hn_ne : ((d + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hab : a = b
      · subst hab
        have h1 : star (z a) * z a = 1 := by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz a]
          norm_num
        simp only [↓reduceIte, h1, mul_one]
        rw [mul_assoc, h1, mul_one]
        push_cast
        field_simp [hn_ne]
        ring
      · simp only [hab, ↓reduceIte, mul_zero, zero_sub]
        push_cast
        field_simp [hn_ne]
    · intro l _ hlb
      rw [wirtDelBar_log_norm_sq_coord hz_ne l b, ite_eq_right hlb.symm, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro k _ hka
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [wirtDel_log_norm_sq_coord hz_ne k a, ite_eq_right hka.symm, mul_zero, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Assuming `ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ` (`1 ≤ d`), let `φP` be the
invariant ambient smooth extension on `ℙ^{d + 1}` and `ψ(u) = φP ((affineChart 0).symm u)` its
restriction to the affine chart `Z₀ = 1`. At any point `z` on the equimodular locus
(`∀ k, ‖z k‖ = 1`), `wirtHessian ψ z` is a real scalar multiple of `rawFubiniStudyMatrix z`. -/
theorem wirtHessian_eq_smul_rawFubiniStudyMatrix_of_extrinsic_sym {d : ℕ} (hd : 1 ≤ d)
    {φ : fermatHypersurface (d + 1) → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ) :
    ∃ φP : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ p : fermatHypersurface (d + 1), φP p.1 = φ p) ∧
      ∀ z : Fin (d + 1) → ℂ, (∀ k : Fin (d + 1), ‖z k‖ = 1) →
        ∃ c₀ : ℝ,
          wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z =
            (c₀ : ℂ) • rawFubiniStudyMatrix z := by
  obtain ⟨φP, hφ_ext, htoric, hperm_P⟩ := fermat_extrinsic_sym_invariance hconj
  exact ⟨φP, hφ_ext, fun z hz ↦ ⟨_, wirtHessian_of_toric_perm_inv_eq hd φP htoric hperm_P z hz⟩⟩

/-- At any point `z` on the equimodular locus in the chart `Z₀ = 1` (`∀ k, ‖z k‖ = 1` and
`Q_{d + 1}(1, z) = 0`), the pulled-back `π`-normalized Fubini–Study determinant equals
`((n + 1) π)^{-d}` (`n = d + 1`). -/
theorem equimodular_pullback_fs_det {d : ℕ} (z : Fin (d + 1) → ℂ)
    (hz : ∀ k : Fin (d + 1), ‖z k‖ = 1)
    (hZ : MvPolynomial.eval (Fin.cons 1 z) (fermatPoly (d + 1)) = 0) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    let J := hypersurfacePullbackJacobian grad
    (J * normalizedFubiniStudyMatrix z * Jᴴ).det =
      (((((d + 1 + 1 : ℕ) : ℝ) * Real.pi) ^ d)⁻¹ : ℂ) := by
  intro grad J
  have hpderiv (j : Fin (d + 2)) :
      MvPolynomial.pderiv j (fermatPoly (d + 1)) =
        MvPolynomial.C ((d + 1 + 1 : ℕ) : ℂ) * MvPolynomial.X j ^ (d + 1) := by
    classical
    rw [fermatPoly_def, map_sum, Finset.sum_eq_single j]
    · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
    · intro i _ hij
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]; simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hgrad_norm (k : Fin (d + 1)) : ‖grad k‖ ^ 2 = ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    dsimp only [grad]
    rw [hpderiv, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Fin.cons_succ,
      norm_mul, norm_pow, hz k, one_pow, mul_one, Complex.norm_natCast]
  have hgrad_norm' (k : Fin (d + 1)) :
      ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))‖ ^ 2 =
        ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := hgrad_norm k
  have hu0_norm :
      ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv 0 (fermatPoly (d + 1)))‖ ^ 2 =
        ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hpderiv, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Fin.cons_zero,
      norm_mul, norm_pow, norm_one, one_pow, mul_one, Complex.norm_natCast]
  have hlast : grad (Fin.last d) ≠ 0 := by
    intro h0
    have hn := hgrad_norm (Fin.last d)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hn
    have hpos : (0 : ℝ) < ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have hr2 : TauCeti.fsR2 z = ((d + 1 + 1 : ℕ) : ℝ) := by
    rw [TauCeti.fsR2_def]
    simp only [hz, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hraw := pullbacked_fs_det (fermatPoly_isHomogeneous (d + 1)) z hZ hlast
  change (J * rawFubiniStudyMatrix z * Jᴴ).det = _ at hraw
  rw [hu0_norm] at hraw
  simp only [hgrad_norm'] at hraw
  rw [hr2] at hraw
  have hnorm_mat :
      J * normalizedFubiniStudyMatrix z * Jᴴ =
        ((Real.pi : ℂ)⁻¹) • (J * rawFubiniStudyMatrix z * Jᴴ) := by
    ext i j
    simp only [normalizedFubiniStudyMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
  rw [hnorm_mat, Matrix.det_smul, Fintype.card_fin, hraw]
  have hsum :
      (((d + 1 + 1 : ℕ) : ℝ) ^ 2 + ∑ _ : Fin (d + 1), ((d + 1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) =
        ((d + 1 + 1 : ℕ) : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hlast_norm :
      (‖MvPolynomial.eval (Fin.cons 1 z)
          (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ : ℂ) ^ 2 =
        ((d + 1 + 1 : ℕ) : ℂ) ^ 2 := by
    exact_mod_cast hgrad_norm (Fin.last d)
  rw [hsum, hlast_norm]
  have hn_ne : ((d + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [mul_pow, inv_pow]
  field_simp [hn_ne, hpi_ne]
  ring

/-- **Equimodular locus flat metric**: assuming
`ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ` (`1 ≤ d`, `n = d + 1`), let `φP` be the
invariant smooth ambient extension of `φ`. At any point `z` on the equimodular locus in the
affine chart `Z₀ = 1` (`∀ k, ‖z k‖ = 1` and `Q_{d + 1}(1, z) = 0`), any positive-definite flat
metric `g_fl = J (g_FS^{(π)}(z) + ∂∂̄ ψ(z)) Jᴴ` (`ψ(u) = φP ((affineChart 0).symm u)`)
satisfying `det g_fl = κ / ‖∂Q_{d + 1}/∂Z_{d + 1}(1, z)‖²` equals
`((n + 1) π λ) • (J g_FS^{(π)}(z) Jᴴ)` with `λ = (κ / (n + 1)²)^{1 / d}`. -/
theorem equimodular_flat_metric {d : ℕ} (hd : 1 ≤ d) {κ : ℝ}
    {φ : fermatHypersurface (d + 1) → ℝ}
    (hconj : ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ) :
    ∃ φP : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ p : fermatHypersurface (d + 1), φP p.1 = φ p) ∧
      ∀ z : Fin (d + 1) → ℂ,
        (∀ k : Fin (d + 1), ‖z k‖ = 1) →
        MvPolynomial.eval (Fin.cons 1 z) (fermatPoly (d + 1)) = 0 →
        let grad := fun k : Fin (d + 1) ↦
          MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
        let J := hypersurfacePullbackJacobian grad
        let g_fl := J * (normalizedFubiniStudyMatrix z +
          wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z) *
          Jᴴ
        g_fl.PosDef →
        g_fl.det.re = κ / ‖MvPolynomial.eval (Fin.cons 1 z)
          (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2 →
        g_fl = ((((d + 1 + 1 : ℕ) : ℝ) * Real.pi *
            (κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ)) : ℝ) : ℂ) •
          (J * normalizedFubiniStudyMatrix z * Jᴴ) := by
  obtain ⟨φP, hφ_ext, hwirt⟩ := wirtHessian_eq_smul_rawFubiniStudyMatrix_of_extrinsic_sym hd hconj
  refine ⟨φP, hφ_ext, ?_⟩
  intro z hz hZ grad J g_fl hg_pos hg_ma
  obtain ⟨c₀, hc₀⟩ := hwirt z hz
  let μ : ℝ := 1 + c₀ * Real.pi
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hraw_eq : rawFubiniStudyMatrix z = (Real.pi : ℂ) • normalizedFubiniStudyMatrix z := by
    ext i j
    simp only [normalizedFubiniStudyMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hpi_ne]
  have hg_smul : g_fl = (μ : ℂ) • (J * normalizedFubiniStudyMatrix z * Jᴴ) := by
    dsimp only [g_fl]
    have hsum_mat :
        normalizedFubiniStudyMatrix z +
            wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z =
          (μ : ℂ) • normalizedFubiniStudyMatrix z := by
      rw [hc₀, hraw_eq, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, μ]
      push_cast
      ring
    rw [hsum_mat, Matrix.mul_smul, Matrix.smul_mul]
  have hμ_pos : 0 < μ := by
    let i0 : Fin d := ⟨0, by omega⟩
    let v : Fin d → ℂ := Pi.single i0 1
    have hv : v ≠ 0 := fun h ↦ by have := congrFun h i0; simp [v] at this
    let w : Fin (d + 1) → ℂ := Jᴴ *ᵥ v
    have hw : w ≠ 0 := by
      intro h0
      have hw0 := congrFun h0 (Fin.castSucc i0)
      simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, J,
        hypersurfacePullbackJacobian_apply_castSucc, Pi.zero_apply] at hw0
      rw [Finset.sum_eq_single i0] at hw0
      · simp [v] at hw0
      · intro j _ hji; simp [v, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hquad_eq :
        star v ⬝ᵥ (g_fl *ᵥ v) =
          ((μ * Real.pi⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ w)) := by
      rw [hg_smul, Matrix.smul_mulVec, dotProduct_smul]
      have hpull :
          star v ⬝ᵥ ((J * normalizedFubiniStudyMatrix z * Jᴴ) *ᵥ v) =
            ((Real.pi⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ w)) := by
        have h1 :
            (J * normalizedFubiniStudyMatrix z * Jᴴ) *ᵥ v =
              J *ᵥ (((Real.pi : ℂ)⁻¹) • (rawFubiniStudyMatrix z *ᵥ w)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          congr 1
          ext a
          simp [normalizedFubiniStudyMatrix_def, Matrix.smul_mulVec, w]
        have hstarw : star w = star v ᵥ* J := by
          dsimp only [w]
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [h1, Matrix.mulVec_smul, dotProduct_smul, Matrix.dotProduct_mulVec, ← hstarw]
        simp only [smul_eq_mul, Complex.ofReal_inv]
      rw [hpull]
      simp only [smul_eq_mul, Complex.ofReal_mul]
      ring
    have hg_re_pos : 0 < (star v ⬝ᵥ (g_fl *ᵥ v)).re :=
      (RCLike.pos_iff.mp (hg_pos.dotProduct_mulVec_pos hv)).1
    have hfs_pos := (rawFubiniStudyMatrix_posDef z).dotProduct_mulVec_pos hw
    have hfs_re_pos : 0 < (star w ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ w)).re :=
      (RCLike.pos_iff.mp hfs_pos).1
    have hre_eq :
        (star v ⬝ᵥ (g_fl *ᵥ v)).re =
          μ * Real.pi⁻¹ * (star w ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ w)).re := by
      rw [hquad_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_eq] at hg_re_pos
    have hden_pos : 0 < Real.pi⁻¹ * (star w ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ w)).re :=
      mul_pos (inv_pos.mpr Real.pi_pos) hfs_re_pos
    nlinarith
  have hgrad_last :
      ‖MvPolynomial.eval (Fin.cons 1 z)
          (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2 =
        ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    have hpderiv :
        MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)) =
          MvPolynomial.C ((d + 1 + 1 : ℕ) : ℂ) * MvPolynomial.X (Fin.last d).succ ^ (d + 1) := by
      classical
      rw [fermatPoly_def, map_sum, Finset.sum_eq_single (Fin.last d).succ]
      · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
      · intro i _ hij
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]; simp
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [hpderiv, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Fin.cons_succ,
      norm_mul, norm_pow, hz (Fin.last d), one_pow, mul_one, Complex.norm_natCast]
  have hfs_det := equimodular_pullback_fs_det z hz hZ
  change (J * normalizedFubiniStudyMatrix z * Jᴴ).det = _ at hfs_det
  have hdet_eq :
      (μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi)) ^ d =
        κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : g_fl.det.re = (μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi)) ^ d := by
      rw [hg_smul, Matrix.det_smul, Fintype.card_fin, hfs_det]
      have hcast :
          ((μ : ℂ) ^ d * (((((d + 1 + 1 : ℕ) : ℝ) * Real.pi) ^ d)⁻¹ : ℂ)) =
            (((μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi)) ^ d : ℝ) : ℂ) := by
        rw [div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
          Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv]
      rw [hcast, Complex.ofReal_re]
    rw [← h1, hg_ma, hgrad_last]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase_nonneg : 0 ≤ μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi) :=
    div_nonneg hμ_pos.le (by positivity)
  have hratio :
      μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi) =
        (κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ)) := by
    rw [← hdet_eq, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hd0,
      Real.rpow_one]
  have hμ_eq :
      μ = ((d + 1 + 1 : ℕ) : ℝ) * Real.pi *
        (κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ)) := by
    have hden_ne : ((d + 1 + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
    exact ((div_eq_iff hden_ne).mp hratio).trans (mul_comm _ _)
  rw [hg_smul, hμ_eq]

/-! ### Part 4: Joint Non-Vacuity for Proposition 6.5 -/

private lemma pderiv_fermatPoly_eq_local (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial.pderiv j (fermatPoly n) =
      MvPolynomial.C ((n + 1 : ℕ) : ℂ) * MvPolynomial.X j ^ n := by
  classical
  rw [fermatPoly_def, map_sum, Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
  · intro i _ hij
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma ambientGradNormSqRatio_fermatPoly_eq (n : ℕ) :
    (fun p : ℙ ℂ (Fin (n + 1) → ℂ) ↦ ((n + 1 : ℝ) ^ 2) * projPowerSum n n p) =
      ambientGradNormSqRatio (fermatPoly n) := by
  ext p
  induction p using Projectivization.ind with | h Z hZ =>
    rw [ambientGradNormSqRatio_mk (fermatPoly_isHomogeneous n), projPowerSum_mk]
    have hnum : (∑ i : Fin (n + 1),
        ‖MvPolynomial.eval Z (MvPolynomial.pderiv i (fermatPoly n))‖ ^ 2) =
        ((n + 1 : ℝ) ^ 2) * ∑ i : Fin (n + 1), ‖Z i‖ ^ (2 * n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_fermatPoly_eq_local, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
        norm_mul, Complex.norm_natCast, mul_pow, norm_pow, ← pow_mul, mul_comm n 2]
      push_cast
      rfl
    rw [hnum, mul_div_assoc]

private lemma contMDiff_ambientGradNormSqRatio_fermatPoly (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (ambientGradNormSqRatio (fermatPoly n)) := by
  rw [← ambientGradNormSqRatio_fermatPoly_eq]
  exact contMDiff_const.mul (contMDiff_projPowerSum n n)

private lemma sum_insertNth_exp_pow {d m : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let u : Fin (d + 1) → ℂ := fun k ↦ (Real.exp (Pi.single (M := fun _ ↦ ℝ) i0 s k / 2) : ℂ)
    ∑ i : Fin (d + 2), ‖Fin.insertNth (α := fun _ ↦ ℂ) 0 (1 : ℂ) u i‖ ^ (2 * m) =
      ((d + 1 : ℕ) : ℝ) + (Real.exp s) ^ m := by
  intro i0 u
  rw [Fin.sum_univ_succ]
  simp only [Fin.insertNth_zero, Fin.cons_zero, norm_one, one_pow, Fin.cons_succ, cast_eq]
  have hterm (k : Fin (d + 1)) :
      ‖u k‖ ^ (2 * m) = if k = i0 then (Real.exp s) ^ m else 1 := by
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, pow_mul, sq, ← Real.exp_add]
    by_cases hk : k = i0
    · subst hk; simp [add_halves]
    · rw [Pi.single_eq_of_ne hk]
      simp [hk]
  have hsum_eq : (∑ k : Fin (d + 1), ‖u k‖ ^ (2 * m)) =
      ∑ k : Fin (d + 1), (if k = i0 then (Real.exp s) ^ m else 1) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  simp only [↓reduceIte]
  have herase : ∑ k ∈ Finset.univ.erase i0, (if k = i0 then (Real.exp s) ^ m else (1 : ℝ)) =
      (d : ℝ) := by
    have h1 : ∑ k ∈ Finset.univ.erase i0, (if k = i0 then (Real.exp s) ^ m else (1 : ℝ)) =
        ∑ _ ∈ Finset.univ.erase i0, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_fin, nsmul_eq_mul, mul_one]
    have hsub : ((d + 1 - 1 : ℕ) : ℝ) = (d : ℝ) := by simp
    exact hsub
  rw [herase]
  push_cast
  ring

private lemma hessReal_comp_proj0 {h h' : ℝ → ℝ} {h'' : ℝ}
    (hh : ∀ s, HasDerivAt h (h' s) s) (hh' : HasDerivAt h' h'' 0) :
    hessReal (fun x : Fin 1 → ℝ ↦ h (x 0)) 0 0 0 = h'' := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have h1 (x : Fin 1 → ℝ) : realPartDeriv (fun y : Fin 1 → ℝ ↦ h (y 0)) x 0 = h' (x 0) := by
    have hfd := (hh (p0 x)).hasFDerivAt.comp x p0.hasFDerivAt
    rw [realPartDeriv_def]
    change fderiv ℝ (h ∘ p0) x (Pi.single 0 1) = h' (x 0)
    rw [hfd.fderiv]
    simp [p0]
  have hfun : (fun x : Fin 1 → ℝ ↦ realPartDeriv (fun y : Fin 1 → ℝ ↦ h (y 0)) x 0) =
      fun x ↦ h' (x 0) := funext h1
  rw [hessReal, hfun, realPartDeriv_def]
  have hfd2 := hh'.hasFDerivAt.comp (0 : Fin 1 → ℝ) p0.hasFDerivAt
  change fderiv ℝ (h' ∘ p0) 0 (Pi.single 0 1) = h''
  rw [hfd2.fderiv]
  simp [p0]

/-- On the equimodular locus (`∀ k, ‖z k‖ = 1`) in the affine chart `Z₀ = 1`, the Wirtinger
Hessian of `projPowerSum (d + 1) (d + 1)` equals `c₀ • rawFubiniStudyMatrix z` with
`c₀ = (d + 1) d / (d + 2)^d > 0`. -/
theorem wirtHessian_projPowerSum_equimodular {d : ℕ} (hd : 1 ≤ d) :
    let φP : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨projPowerSum (d + 1) (d + 1), contMDiff_projPowerSum (d + 1) (d + 1)⟩
    let c₀ : ℝ :=
      ((d + 1 : ℕ) : ℝ) * (d : ℝ) / ((d + 1 + 1 : ℕ) : ℝ) ^ d
    0 < c₀ ∧
      ∀ z : Fin (d + 1) → ℂ, (∀ k : Fin (d + 1), ‖z k‖ = 1) →
        wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z =
          (c₀ : ℂ) • rawFubiniStudyMatrix z := by
  intro φP c₀
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  refine ⟨hc₀_pos, ?_⟩
  let ψ : (Fin (d + 1) → ℂ) → ℝ :=
    fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)
  let g : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ ψ (fun k ↦ (Real.exp (x k / 2) : ℂ))
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contMDiff_iff_contDiff.mp
      (φP.contMDiff.comp (TauCeti.contMDiff_affineChart_symm_real (0 : Fin (d + 2)) ∞))
  have hg_cd : ContDiff ℝ 2 g := by
    have hexp : ContDiff ℝ ∞ (fun x : Fin (d + 1) → ℝ ↦
        fun k : Fin (d + 1) ↦ (Real.exp (x k / 2) : ℂ)) :=
      contDiff_pi.mpr fun k ↦
        Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) k).div_const 2))
    exact (hψ_cd.comp hexp).of_le (by simp)
  let h : ℝ → ℝ := fun s ↦
    (((d + 1 : ℕ) : ℝ) + (Real.exp s) ^ (d + 1)) /
      (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ (d + 1)
  let h' : ℝ → ℝ := fun s ↦
    ((d + 1 : ℕ) : ℝ) ^ 2 * ((Real.exp s) ^ (d + 1) - Real.exp s) /
      (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ (d + 2)
  let h'' : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) / ((d + 1 + 1 : ℕ) : ℝ) ^ (d + 2)
  have hh (s : ℝ) : HasDerivAt h (h' s) s := by
    have hden_pos : 0 < ((d + 1 : ℕ) : ℝ) + Real.exp s := by positivity
    have hnum_d : HasDerivAt (fun t ↦ ((d + 1 : ℕ) : ℝ) + (Real.exp t) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (Real.exp s) ^ d * Real.exp s) s := by
      simpa using (hasDerivAt_const s (((d + 1 : ℕ) : ℝ))).fun_add
        ((Real.hasDerivAt_exp s).fun_pow (d + 1))
    have hden_d : HasDerivAt (fun t ↦ (((d + 1 : ℕ) : ℝ) + Real.exp t) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ d * Real.exp s) s := by
      simpa using ((hasDerivAt_const s (((d + 1 : ℕ) : ℝ))).fun_add
        (Real.hasDerivAt_exp s)).fun_pow (d + 1)
    have hq := hnum_d.div hden_d (pow_ne_zero (d + 1) hden_pos.ne')
    convert hq using 1
    dsimp only [h']
    have hd1 : ((d + 1 : ℕ) : ℝ) + Real.exp s ≠ 0 := hden_pos.ne'
    have hpow1 : (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ (d + 2) =
        (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ d * (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ 2 := by
      ring
    have hpow2 : (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ (d + 1) =
        (((d + 1 : ℕ) : ℝ) + Real.exp s) ^ d * (((d + 1 : ℕ) : ℝ) + Real.exp s) := by
      ring
    have hexp1 : (Real.exp s) ^ (d + 1) = (Real.exp s) ^ d * Real.exp s := pow_succ _ _
    rw [hpow1, hpow2, hexp1]
    field_simp [hd1]
    ring
  have hh' : HasDerivAt h' h'' 0 := by
    have hden0 : ((d + 1 : ℕ) : ℝ) + Real.exp 0 = ((d + 1 + 1 : ℕ) : ℝ) := by
      rw [Real.exp_zero]; push_cast; ring
    have hden_ne : (((d + 1 : ℕ) : ℝ) + Real.exp 0) ^ (d + 2) ≠ 0 := by
      rw [hden0]; positivity
    have hnum_d : HasDerivAt
        (fun t ↦ ((d + 1 : ℕ) : ℝ) ^ 2 * ((Real.exp t) ^ (d + 1) - Real.exp t))
        (((d + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ)) 0 := by
      have h1 : HasDerivAt (fun t ↦ (Real.exp t) ^ (d + 1) - Real.exp t) (d : ℝ) 0 := by
        have hd1 := ((Real.hasDerivAt_exp 0).fun_pow (d + 1)).fun_sub (Real.hasDerivAt_exp 0)
        convert hd1 using 1
        simp [Real.exp_zero]
      simpa using h1.const_mul (((d + 1 : ℕ) : ℝ) ^ 2)
    have hden_d : HasDerivAt (fun t ↦ (((d + 1 : ℕ) : ℝ) + Real.exp t) ^ (d + 2))
        (((d + 2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + Real.exp 0) ^ (d + 1) * Real.exp 0) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (((d + 1 : ℕ) : ℝ))).fun_add
        (Real.hasDerivAt_exp 0)).fun_pow (d + 2)
    have hq := hnum_d.div hden_d hden_ne
    convert hq using 1
    rw [hden0]
    simp only [Real.exp_zero, one_pow, sub_self, mul_zero]
    dsimp only [h'']
    have hd2_ne : ((d + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow2 : (((d + 1 + 1 : ℕ) : ℝ) ^ (d + 2)) ^ 2 =
        ((d + 1 + 1 : ℕ) : ℝ) ^ (d + 2) * ((d + 1 + 1 : ℕ) : ℝ) ^ (d + 2) := by ring
    rw [hpow2]
    field_simp [hd2_ne]
    push_cast
    ring
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let T1 : (Fin 1 → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := p0.smulRight (Pi.single i0 (1 : ℝ))
  have hg_line (s : ℝ) : g (Pi.single i0 s) = h s := by
    dsimp only [g, ψ, φP]
    rw [Projectivization.affineChart_symm_apply]
    change projPowerSum (d + 1) (d + 1)
        (Projectivization.mk ℂ (Fin.insertNth 0 1
          (fun k ↦ (Real.exp (Pi.single (M := fun _ ↦ ℝ) i0 s k / 2) : ℂ))) _) = h s
    rw [projPowerSum_mk]
    simpa [h, i0] using congrArg₂ (· / ·)
      (sum_insertNth_exp_pow (m := d + 1) hd s)
      (congrArg (· ^ (d + 1)) (sum_insertNth_exp_pow (m := 1) hd s))
  have hcomp_eq : g ∘ T1 = fun x : Fin 1 → ℝ ↦ h (x 0) := by
    ext x
    have hTx : T1 x = Pi.single i0 (x 0) := by
      ext k
      simp only [T1, p0, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i0
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    change g (T1 x) = h (x 0)
    rw [hTx, hg_line]
  have hsec : hessReal g 0 i0 i0 = h'' := by
    have hT1_1 : T1 (Pi.single 0 1) = Pi.single i0 1 := by ext k; simp [T1, p0]
    have h2 := secondFDeriv_comp_clm_zero hg_cd T1 0 0
    rw [hcomp_eq, hessReal_comp_proj0 hh hh', hT1_1] at h2
    rw [Finset.sum_eq_single i0] at h2
    · rw [Finset.sum_eq_single i0] at h2
      · simpa using h2.symm
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hb; exact absurd (Finset.mem_univ i0) hb
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Pi.single_eq_of_ne ha]
    · intro ha; exact absurd (Finset.mem_univ i0) ha
  have hw := wirtHessian_of_toric_perm_inv_eq hd φP
    (fun θ p ↦ projPowerSum_toricUnitary θ p) (fun σ p ↦ projPowerSum_permUnitary σ p)
  intro z hz
  have hwall := hw z hz
  have hc_eq :
      ((d + 1 + 1 : ℕ) : ℝ) ^ 2 / ((d + 1 : ℕ) : ℝ) * hessReal g 0 i0 i0 = c₀ := by
    rw [hsec]
    dsimp only [h'', c₀]
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2_ne : ((d + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : ((d + 1 + 1 : ℕ) : ℝ) ^ (d + 2) =
        ((d + 1 + 1 : ℕ) : ℝ) ^ d * ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [hpow]
    field_simp [hd1_ne, hd2_ne]
  change wirtHessian ψ z = _ at hwall
  rwa [hc_eq] at hwall

private lemma pullback_normalizedFS_smul_posDef {d : ℕ} (grad : Fin (d + 1) → ℂ)
    (z : Fin (d + 1) → ℂ) {μ : ℝ} (hμ : 0 < μ) :
    let J := hypersurfacePullbackJacobian grad
    ((μ : ℂ) • (J * normalizedFubiniStudyMatrix z * Jᴴ)).PosDef := by
  intro J
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hnorm_herm : (normalizedFubiniStudyMatrix z).IsHermitian := by
      rw [normalizedFubiniStudyMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        star_inv₀, Complex.star_def, Complex.conj_ofReal,
        (rawFubiniStudyMatrix_isHermitian z).eq]
    rw [hnorm_herm.eq, Matrix.mul_assoc]
  · obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
    let w : Fin (d + 1) → ℂ := Jᴴ *ᵥ v
    have hw : w ≠ 0 := by
      intro h0
      have hw0 := congrFun h0 (Fin.castSucc i0)
      simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, J,
        hypersurfacePullbackJacobian_apply_castSucc, Pi.zero_apply] at hw0
      rw [Finset.sum_eq_single i0] at hw0
      · simp only [↓reduceIte, star_one, one_mul] at hw0; exact hi0 hw0
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hquad_eq :
        star v ⬝ᵥ (((μ : ℂ) • (J * normalizedFubiniStudyMatrix z * Jᴴ)) *ᵥ v) =
          ((μ * Real.pi⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ w)) := by
      have h1 :
          (J * normalizedFubiniStudyMatrix z * Jᴴ) *ᵥ v =
            J *ᵥ (((Real.pi : ℂ)⁻¹) • (rawFubiniStudyMatrix z *ᵥ w)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        congr 1; ext a; simp [normalizedFubiniStudyMatrix_def, Matrix.smul_mulVec, w]
      have hstarw : star w = star v ᵥ* J := by
        dsimp only [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.smul_mulVec, dotProduct_smul, h1, Matrix.mulVec_smul, dotProduct_smul,
        Matrix.dotProduct_mulVec, ← hstarw]
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    have hfs_pos := (rawFubiniStudyMatrix_posDef z).dotProduct_mulVec_pos hw
    obtain ⟨hfs_re, hfs_im⟩ := RCLike.pos_iff.mp hfs_pos
    rw [hquad_eq, RCLike.pos_iff]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hfs_re hfs_im ⊢
    rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      zero_mul, add_zero, hfs_im, mul_zero]
    exact ⟨mul_pos (mul_pos hμ (inv_pos.mpr Real.pi_pos)) hfs_re, rfl⟩

/-- **Joint non-vacuity for `equimodular_flat_metric`**: for every dimension `1 ≤ d`, the explicit
smooth potential `φ = ambientGradNormSqRatio (fermatPoly (d + 1))` (with ambient extension `φP`
itself) satisfies `ExtrinsicSymmetriesConjecture` and realizes all hypotheses of
`equimodular_flat_metric` simultaneously across the nonempty equimodular locus for an explicit
positive `κ`. -/
theorem equimodular_flat_metric_nonvacuous {d : ℕ} (hd : 1 ≤ d) :
    let φ : fermatHypersurface (d + 1) → ℝ :=
      fun p ↦ ambientGradNormSqRatio (fermatPoly (d + 1)) p.1
    ∃ (φP : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯) (κ : ℝ),
      0 < κ ∧
      ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ ∧
      (∀ p : fermatHypersurface (d + 1), φP p.1 = φ p) ∧
      projDiffSym (d + 1) φP =
        projDiffSym (d + 1) (ambientGradNormSqRatio (fermatPoly (d + 1))) ∧
      (∃ z : Fin (d + 1) → ℂ,
        (∀ k : Fin (d + 1), ‖z k‖ = 1) ∧
        MvPolynomial.eval (Fin.cons 1 z) (fermatPoly (d + 1)) = 0) ∧
      (∀ z : Fin (d + 1) → ℂ,
        (∀ k : Fin (d + 1), ‖z k‖ = 1) →
        MvPolynomial.eval (Fin.cons 1 z) (fermatPoly (d + 1)) = 0 →
        let grad := fun k : Fin (d + 1) ↦
          MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
        let J := hypersurfacePullbackJacobian grad
        let g_fl := J * (normalizedFubiniStudyMatrix z +
          wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z) *
          Jᴴ
        g_fl.PosDef ∧
        g_fl.det.re = κ / ‖MvPolynomial.eval (Fin.cons 1 z)
          (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2) := by
  intro φ
  let φP : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨ambientGradNormSqRatio (fermatPoly (d + 1)),
      contMDiff_ambientGradNormSqRatio_fermatPoly (d + 1)⟩
  let φS : C^∞⟮𝓘(ℝ, Fin (d + 1) → ℂ), ℙ ℂ (Fin (d + 2) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨projPowerSum (d + 1) (d + 1), contMDiff_projPowerSum (d + 1) (d + 1)⟩
  let c_s : ℝ := ((d + 1 : ℕ) : ℝ) * (d : ℝ) / ((d + 1 + 1 : ℕ) : ℝ) ^ d
  obtain ⟨hc_s_pos, hwirt_s⟩ := wirtHessian_projPowerSum_equimodular hd
  let c₀ : ℝ := ((d + 1 + 1 : ℕ) : ℝ) ^ 2 * c_s
  let μ : ℝ := 1 + c₀ * Real.pi
  have hμ_pos : 0 < μ := by
    have hc₀_pos : 0 < c₀ := mul_pos (by positivity) hc_s_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  let κ : ℝ := ((d + 1 + 1 : ℕ) : ℝ) ^ 2 * (μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi)) ^ d
  have hκ_pos : 0 < κ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hconj : ExtrinsicSymmetriesConjecture (fermatPoly (d + 1)) φ :=
    (ExtrinsicSymmetriesConjecture_def _ _).mpr ⟨φP, fun _ ↦ rfl, rfl⟩
  refine ⟨φP, κ, hκ_pos, hconj, fun _ ↦ rfl, rfl, ?_, ?_⟩
  · obtain ⟨hopen, hnorm⟩ :=
      equimodular_chart_norm_eq_one (equimodularPoint_isEquimodular (d + 1) (by omega))
    refine ⟨Projectivization.affineChart (0 : Fin (d + 2)) (equimodularPoint (d + 1)), hnorm, ?_⟩
    have hmem := (equimodularPoint_isEquimodular (d + 1) (by omega)).1
    rw [mem_fermatHypersurface_affineChart_zero_iff (d + 1) hopen] at hmem
    rw [eval_fermatPoly, Fin.sum_univ_succ, Fin.cons_zero, one_pow]
    simpa only [Fin.cons_succ] using hmem
  · intro z hz hZ grad J g_fl
    have hψ_eq :
        (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) =
          fun u ↦ ((d + 1 + 1 : ℕ) : ℝ) ^ 2 *
            φS ((Projectivization.affineChart (0 : Fin (d + 2))).symm u) := by
      ext u
      change ambientGradNormSqRatio (fermatPoly (d + 1)) _ = _
      rw [← ambientGradNormSqRatio_fermatPoly_eq]
      dsimp only [φS]
      push_cast; rfl
    have hψS_cd : ContDiffAt ℝ 2
        (fun u ↦ φS ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z :=
      (contMDiff_iff_contDiff.mp
        (φS.contMDiff.comp (TauCeti.contMDiff_affineChart_symm_real (0 : Fin (d + 2)) ∞))).of_le
        (by simp) |>.contDiffAt
    have hwirt_P :
        wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u)) z =
          (c₀ : ℂ) • rawFubiniStudyMatrix z := by
      rw [hψ_eq, wirtHessian_const_mul (((d + 1 + 1 : ℕ) : ℝ) ^ 2) hψS_cd, hwirt_s z hz,
        smul_smul]
      congr 1
      dsimp only [c₀, c_s]
      push_cast; rfl
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hraw_eq : rawFubiniStudyMatrix z = (Real.pi : ℂ) • normalizedFubiniStudyMatrix z := by
      ext i j
      simp only [normalizedFubiniStudyMatrix_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hpi_ne]
    have hg_smul : g_fl = (μ : ℂ) • (J * normalizedFubiniStudyMatrix z * Jᴴ) := by
      dsimp only [g_fl]
      have hsum_mat :
          normalizedFubiniStudyMatrix z +
              wirtHessian (fun u ↦ φP ((Projectivization.affineChart (0 : Fin (d + 2))).symm u))
                z = (μ : ℂ) • normalizedFubiniStudyMatrix z := by
        rw [hwirt_P, hraw_eq, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, μ]
        push_cast; ring
      rw [hsum_mat, Matrix.mul_smul, Matrix.smul_mul]
    refine ⟨?_, ?_⟩
    · rw [hg_smul]
      exact pullback_normalizedFS_smul_posDef grad z hμ_pos
    · have hfs_det := equimodular_pullback_fs_det z hz hZ
      change (J * normalizedFubiniStudyMatrix z * Jᴴ).det = _ at hfs_det
      have hgrad_last :
          ‖MvPolynomial.eval (Fin.cons 1 z)
              (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2 =
            ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        rw [pderiv_fermatPoly_eq_local, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
          Fin.cons_succ, norm_mul, norm_pow, hz (Fin.last d), one_pow, mul_one,
          Complex.norm_natCast]
      rw [hg_smul, Matrix.det_smul, Fintype.card_fin, hfs_det, hgrad_last]
      have hcast :
          ((μ : ℂ) ^ d * (((((d + 1 + 1 : ℕ) : ℝ) * Real.pi) ^ d)⁻¹ : ℂ)) =
            (((μ / (((d + 1 + 1 : ℕ) : ℝ) * Real.pi)) ^ d : ℝ) : ℂ) := by
        rw [div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
          Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv]
      rw [hcast, Complex.ofReal_re]
      dsimp only [κ]
      have hd2_ne : ((d + 1 + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hd2_ne]

end Papers.arxiv_2412_19778
