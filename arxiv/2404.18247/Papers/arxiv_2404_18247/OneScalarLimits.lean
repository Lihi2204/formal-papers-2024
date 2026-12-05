module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v1), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.OneScalarModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Appendix B Limiting Cases of the One-Scalar 1D Model

Formalization of the three limiting cases (`h₁ = 0` with `6×6` Lax pair, `h₀ = 0`, and `Q₀ = 0`
with Erratum #3 `J₃`), including Poisson commutativity with integral terms and linear independence
of the conserved currents in each limit, under standard Lean axioms.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v1`):
  Appendix `\ref{sec:A}` (`1828-1906`).
-/

public section

namespace Papers.arxiv_2404_18247

open InnerProductSpace Matrix TauCeti
open scoped Real

/-! ### 0. Local Diagonal 3-DOF and Block-Diagonal Helpers -/

section LimitHelpers

private theorem cfg3_ext {a b : Config3} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (h₂ : a 2 = b 2) :
    a = b := by ext i; fin_cases i <;> assumption

private theorem inner_eq_sum (u v : Config3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring

private noncomputable def coordProj (i : Fin 3) : Config3 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem coordProj_apply (i : Fin 3) (v : Config3) : coordProj i v = v i := by rfl

private theorem hfd_coord (i : Fin 3) (x : Config3) :
    HasFDerivAt (fun v : Config3 ↦ v i) (coordProj i) x := (coordProj i).hasFDerivAt

private theorem hfd_fst (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.1 i)
      ((coordProj i).comp (.fst ℝ Config3 Config3)) z :=
  ((coordProj i).comp (.fst ℝ Config3 Config3)).hasFDerivAt

private theorem hfd_snd (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 i)
      ((coordProj i).comp (.snd ℝ Config3 Config3)) z :=
  ((coordProj i).comp (.snd ℝ Config3 Config3)).hasFDerivAt

private theorem clm_eq_innerSL {D : Config3 →L[ℝ] ℝ} {a₀ a₁ a₂ : ℝ}
    (h : ∀ v : Config3, D v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2) :
    D = innerSL ℝ (mkConfig3 a₀ a₁ a₂) :=
  ContinuousLinearMap.ext fun v ↦ by rw [h v, innerSL_apply_apply, inner_eq_sum]; simp

private theorem clm_pair_eq_coprod {D : Config3 × Config3 →L[ℝ] ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h : ∀ p q : Config3,
      D (p, q) = a₀ * p 0 + a₁ * p 1 + a₂ * p 2 + (b₀ * q 0 + b₁ * q 1 + b₂ * q 2)) :
    D = (innerSL ℝ (mkConfig3 a₀ a₁ a₂)).coprod (innerSL ℝ (mkConfig3 b₀ b₁ b₂)) :=
  ContinuousLinearMap.ext fun ⟨p, q⟩ ↦ by
    rw [h p q, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_eq_sum, inner_eq_sum]; simp

private theorem toDual_eq_innerSL (p : Config3) :
    (toDual ℝ Config3 p : StrongDual ℝ Config3) = innerSL ℝ p := by
  ext δ; simp [toDual_apply_apply, innerSL_apply_apply]

private noncomputable def basis3 : Fin 3 → Config3
  | 0 => mkConfig3 1 0 0 | 1 => mkConfig3 0 1 0 | 2 => mkConfig3 0 0 1

private theorem inner_basis3 (v : Config3) (i : Fin 3) : ⟪v, basis3 i⟫_ℝ = v i := by
  fin_cases i <;> simp [inner_eq_sum, basis3]

private theorem inner_basis3_left (i : Fin 3) (v : Config3) : ⟪basis3 i, v⟫_ℝ = v i := by
  rw [real_inner_comm, inner_basis3]

private theorem hfd_snd_proj (i : Fin 3) (z : Config3 × Config3) :
    HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 i)
      ((innerSL ℝ (0 : Config3)).coprod (innerSL ℝ (basis3 i))) z :=
  (hfd_snd i z).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, q⟩ ↦ by
    fin_cases i <;> simp [coordProj_apply, innerSL_apply_apply, inner_eq_sum, basis3])

private theorem hasDerivAt_mkConfig3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ r : ℝ}
    (h₀ : HasDerivAt f₀ d₀ r) (h₁ : HasDerivAt f₁ d₁ r) (h₂ : HasDerivAt f₂ d₂ r) :
    HasDerivAt (fun s ↦ mkConfig3 (f₀ s) (f₁ s) (f₂ s)) (mkConfig3 d₀ d₁ d₂) r := by
  rw [show (fun s ↦ mkConfig3 (f₀ s) (f₁ s) (f₂ s)) = fun s ↦
      f₀ s • basis3 0 + f₁ s • basis3 1 + f₂ s • basis3 2
    from funext fun _ ↦ cfg3_ext (by simp [basis3]) (by simp [basis3]) (by simp [basis3]),
    show mkConfig3 d₀ d₁ d₂ = d₀ • basis3 0 + d₁ • basis3 1 + d₂ • basis3 2
    from cfg3_ext (by simp [basis3]) (by simp [basis3]) (by simp [basis3])]
  exact ((h₀.smul_const _).fun_add (h₁.smul_const _)).fun_add (h₂.smul_const _)

private theorem hasDerivAt_const_on_convex {f : ℝ → ℝ} {U : Set ℝ} (hconv : Convex ℝ U)
    (hf : ∀ t ∈ U, HasDerivAt f 0 t) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ U) (ht₁ : t₁ ∈ U) : f t₁ = f t₀ := by
  have hfd : ∀ t ∈ U, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) U t := fun t ht ↦ by
    rw [show (0 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 0 from by ext; simp]
    exact (hf t ht).hasFDerivAt.hasFDerivWithinAt
  have hle := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := (0 : ℝ)) hfd
    (fun _ _ ↦ by simp) ht₀ ht₁
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem hasDerivAt_sub_mul_integral (F : Config3 × Config3 → ℝ) (g : ℝ → ℝ)
    (γ : ℝ → Config3 × Config3) {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hg : ContinuousOn g U) {R₀ r : ℝ} (hR₀ : R₀ ∈ U) (hr : r ∈ U) (c : ℝ)
    (hF : ∀ t ∈ U, HasDerivAt (fun s ↦ F (γ s)) (c * g t) t) :
    HasDerivAt (fun s ↦ F (γ s) - c * ∫ u in R₀..s, g u) 0 r ∧
      F (γ r) - c * ∫ u in R₀..r, g u = F (γ R₀) := by
  have hd t (ht : t ∈ U) : HasDerivAt (fun s ↦ F (γ s) - c * ∫ u in R₀..s, g u) 0 t :=
    ((hF t ht).fun_sub ((intervalIntegral.integral_hasDerivAt_right
      (hg.mono (hconv.ordConnected.uIcc_subset hR₀ ht)).intervalIntegrable
      (hg.stronglyMeasurableAtFilter hU t ht)
      (hg.continuousAt (hU.mem_nhds ht))).const_mul c)).congr_deriv (sub_self _)
  exact ⟨hd r hr, by
    rw [hasDerivAt_const_on_convex hconv hd hR₀ hr, intervalIntegral.integral_same,
      mul_zero, sub_zero]⟩

private theorem hasDerivAt_comp_ham {F H : Config3 × Config3 → ℝ}
    {DF : Config3 × Config3 →L[ℝ] ℝ} {γ : ℝ → Config3 × Config3} {r d : ℝ}
    (hF : HasFDerivAt F DF (γ r)) (hγ : HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField H (γ r)) r)
    (hd : (stdSymplecticForm (V := Config3)).poissonBracket F H (γ r) = d) :
    HasDerivAt (fun s ↦ F (γ s)) d r :=
  (hF.comp_hasDerivAt r hγ).congr_deriv <| by
    rw [← hF.fderiv, ← SymplecticForm.poissonBracket_eq_fderiv, hd]

private theorem poissonBracket_momCoord_const_dir (i : Fin 3) (G : Config3 × Config3 → ℝ)
    (z : Config3 × Config3) (hG : ∀ t : ℝ, G (z + t • (basis3 i, 0)) = G z) :
    (stdSymplecticForm (V := Config3)).poissonBracket (fun w ↦ w.2 i) G z = 0 := by
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv,
    stdSymplecticForm_hamiltonianVectorField (hfd_snd_proj i z)]
  have hzero : fderiv ℝ G z (basis3 i, (0 : Config3)) = 0 := by
    by_cases hd : DifferentiableAt ℝ G z
    · have hline : HasDerivAt (fun t : ℝ ↦ z + t • (basis3 i, (0 : Config3)))
          (basis3 i, (0 : Config3)) 0 :=
        ((hasDerivAt_const (0 : ℝ) z).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (basis3 i, (0 : Config3)))).congr_deriv
          (by simp)
      have hdf : HasFDerivAt G (fderiv ℝ G z)
          (z + (0 : ℝ) • (basis3 i, (0 : Config3))) := by
        simpa only [zero_smul, add_zero] using hd.hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ G (z + t • (basis3 i, (0 : Config3))))
          (fderiv ℝ G z (basis3 i, (0 : Config3))) 0 :=
        hdf.comp_hasDerivAt 0 hline
      have h2 : HasDerivAt (fun t : ℝ ↦ G (z + t • (basis3 i, (0 : Config3)))) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (G z)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hG)
      exact h1.unique h2
    · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
  rw [neg_zero, hzero, neg_zero]

private noncomputable def diag3Lag (a₀ a₁ a₂ : ℝ) (V : Config3 → ℝ) (x : Config3 × Config3) : ℝ :=
  (1 / 2 : ℝ) * (a₀ * (x.2 0) ^ 2 + a₁ * (x.2 1) ^ 2 + a₂ * (x.2 2) ^ 2) - V x.1

private noncomputable def diag3Mom (a₀ a₁ a₂ : ℝ) (v : Config3) : Config3 :=
  mkConfig3 (a₀ * v 0) (a₁ * v 1) (a₂ * v 2)

private noncomputable def diag3Vel (a₀ a₁ a₂ : ℝ) (p : Config3) : Config3 :=
  mkConfig3 (p 0 / a₀) (p 1 / a₁) (p 2 / a₂)

private noncomputable def diag3Ham (a₀ a₁ a₂ : ℝ) (V : Config3 → ℝ) (z : Config3 × Config3) : ℝ :=
  (1 / 2 : ℝ) * ((z.2 0) ^ 2 / a₀ + (z.2 1) ^ 2 / a₁ + (z.2 2) ^ 2 / a₂) + V z.1

private theorem linearLegendreMap_diag3Lag (a₀ a₁ a₂ : ℝ) (V : Config3 → ℝ)
    {L : Config3 × Config3 → ℝ} {m : Config3 → Config3}
    (hL : ∀ x, L x = diag3Lag a₀ a₁ a₂ V x) (hm : ∀ v, m v = diag3Mom a₀ a₁ a₂ v)
    (q v : Config3) : linearLegendreMap L (q, v) = (q, toDual ℝ Config3 (m v)) := by
  have hf : HasFDerivAt (fun u ↦ L (q, u)) (innerSL ℝ (m v)) v := by
    rw [hm v, diag3Mom, show (fun u ↦ L (q, u)) = fun u ↦ diag3Lag a₀ a₁ a₂ V (q, u)
      from funext fun u ↦ hL _]
    exact ((((((hfd_coord 0 v).pow 2).const_mul a₀).add
      (((hfd_coord 1 v).pow 2).const_mul a₁)).add
      (((hfd_coord 2 v).pow 2).const_mul a₂)).const_mul (1 / 2 : ℝ) |>.sub
      (hasFDerivAt_const (V q) v)).congr_fderiv
      (clm_eq_innerSL fun δ ↦ by simp [coordProj_apply]; ring)
  exact Prod.ext (linearLegendreMap_fst _ _)
    (by rw [linearLegendreMap_snd, hf.fderiv, toDual_eq_innerSL])

private theorem legendreHamiltonian_diag3Lag (a₀ a₁ a₂ : ℝ) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (V : Config3 → ℝ) {L H : Config3 × Config3 → ℝ} {vel : Config3 → Config3}
    (hL : ∀ x, L x = diag3Lag a₀ a₁ a₂ V x) (hH : ∀ z, H z = diag3Ham a₀ a₁ a₂ V z)
    (hvel : ∀ p, vel p = diag3Vel a₀ a₁ a₂ p) (z : Config3 × Config3) :
    legendreHamiltonian L (fun w ↦ vel ((toDual ℝ Config3).symm w.2))
        (z.1, toDual ℝ Config3 z.2) = H z := by
  rw [legendreHamiltonian_apply, LinearIsometryEquiv.symm_apply_apply,
    toDual_apply_apply, inner_eq_sum, hL, hH, hvel, diag3Lag, diag3Ham, diag3Vel]
  simp only [mkConfig3_zero, mkConfig3_one, mkConfig3_two]; field_simp [ha₀, ha₁, ha₂]; ring

private theorem hasFDerivAt_diag3Ham (a₀ a₁ a₂ : ℝ) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (V : Config3 → ℝ) {H : Config3 × Config3 → ℝ} {vel : Config3 → Config3}
    (hH : ∀ w, H w = diag3Ham a₀ a₁ a₂ V w) (hvel : ∀ p, vel p = diag3Vel a₀ a₁ a₂ p)
    {z : Config3 × Config3} {g : Config3} (hV : HasFDerivAt V (innerSL ℝ g) z.1) :
    HasFDerivAt H ((innerSL ℝ g).coprod (innerSL ℝ (vel z.2))) z := by
  have hK := (((((hfd_snd 0 z).pow 2).const_mul a₀⁻¹).add
    (((hfd_snd 1 z).pow 2).const_mul a₁⁻¹)).add
    (((hfd_snd 2 z).pow 2).const_mul a₂⁻¹)).const_mul (1 / 2 : ℝ)
  have hH_eq : H = (fun w : Config3 × Config3 ↦ (1 / 2 : ℝ) *
      (a₀⁻¹ * (w.2 0) ^ 2 + a₁⁻¹ * (w.2 1) ^ 2 + a₂⁻¹ * (w.2 2) ^ 2)) + V ∘ Prod.fst := by
    ext w; rw [hH w]; simp only [diag3Ham, Pi.add_apply, Function.comp_apply, div_eq_mul_inv]
    ring
  rw [hH_eq]
  refine (hK.add (hV.comp z hasFDerivAt_fst)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δq, δp⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    coordProj_apply, smul_eq_mul, hvel z.2, diag3Vel, innerSL_apply_apply, inner_eq_sum,
    mkConfig3_zero, mkConfig3_one, mkConfig3_two]
  field_simp [ha₀, ha₁, ha₂]; ring

private theorem diag3_cyclic_currents (a₀ a₁ a₂ : ℝ) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (V : Config3 → ℝ) {g : Config3 → Config3} (hV : ∀ q, HasFDerivAt V (innerSL ℝ (g q)) q)
    (H : Config3 × Config3 → ℝ) (vel : Config3 → Config3)
    (hH : ∀ z, H z = diag3Ham a₀ a₁ a₂ V z) (hvel : ∀ p, vel p = diag3Vel a₀ a₁ a₂ p)
    (f : Config3 → ℝ) (hf_cont : Continuous f) (γ : ℝ → Config3 × Config3) {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hγ : ∀ s ∈ U, HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField H (γ s)) s)
    (i j : Fin 3) (hi : ∀ q, g q i = 0) (c : ℝ) (hf : ∀ q, g q j = -(c * f q))
    {R₀ R : ℝ} (hR₀ : R₀ ∈ U) (hR : R ∈ U) :
    HasDerivAt (fun s ↦ H (γ s)) 0 R ∧ HasDerivAt (fun s ↦ (γ s).2 i) 0 R ∧
      HasDerivAt (fun s ↦ (γ s).2 j - c * ∫ u in R₀..s, f (γ u).1) 0 R ∧
      (stdSymplecticForm (V := Config3)).poissonBracket H (fun w ↦ w.2 i) (γ R) = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 i) (fun w ↦ w.2 j) (γ R) = 0 := by
  have hdH z := hasFDerivAt_diag3Ham a₀ a₁ a₂ ha₀ ha₁ ha₂ V hH hvel (z := z) (hV z.1)
  have hfc := hf_cont.comp_continuousOn <| continuous_fst.comp_continuousOn fun s hs ↦
    (hγ s hs).continuousAt.continuousWithinAt
  have pb12 z : (stdSymplecticForm (V := Config3)).poissonBracket H (fun w ↦ w.2 i) z = 0 := by
    rw [stdSymplecticForm_poissonBracket (hdH z) (hfd_snd_proj i z),
      inner_basis3, inner_zero_right, sub_zero, hi z.1]
  have pb23 : (stdSymplecticForm (V := Config3)).poissonBracket
      (fun w ↦ w.2 i) (fun w ↦ w.2 j) (γ R) = 0 := by
    rw [stdSymplecticForm_poissonBracket (hfd_snd_proj i (γ R)) (hfd_snd_proj j (γ R)),
      inner_zero_left, inner_zero_right, sub_self]
  have dpj t (ht : t ∈ U) : HasDerivAt (fun s ↦ (γ s).2 j) (c * f (γ t).1) t :=
    hasDerivAt_comp_ham (hfd_snd_proj j (γ t)) (hγ t ht) (by
      rw [stdSymplecticForm_poissonBracket (hfd_snd_proj j (γ t)) (hdH (γ t)),
        inner_zero_left, inner_basis3_left, zero_sub, hf (γ t).1, neg_neg])
  exact ⟨hasDerivAt_comp_ham (hdH (γ R)) (hγ R hR) (SymplecticForm.poissonBracket_self _ _ _),
    hasDerivAt_comp_ham (hfd_snd_proj i (γ R)) (hγ R hR)
      (by rw [← SymplecticForm.neg_poissonBracket, pb12 (γ R), neg_zero]),
    (hasDerivAt_sub_mul_integral (fun w ↦ w.2 j) (fun s ↦ f (γ s).1) γ hU hconv hfc hR₀ hR c
      dpj).1, pb12 (γ R), pb23⟩

private def blockIdx (i : Fin 6) : Fin 3 := ⟨i.1 / 2, by omega⟩
private def localIdx (i : Fin 6) : Fin 2 := ⟨i.1 % 2, by omega⟩

private def blockDiag6 (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if blockIdx i = blockIdx j then B (blockIdx i) (localIdx i) (localIdx j) else 0

private theorem blockDiag6_mul (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag6 A * blockDiag6 B = blockDiag6 (fun b ↦ A b * B b) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag6, blockIdx, localIdx, Matrix.mul_apply, Fin.sum_univ_two]

private theorem adCommutator_blockDiag6 (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    adCommutator (blockDiag6 A) (blockDiag6 B) =
      blockDiag6 (fun b ↦ adCommutator (A b) (B b)) := by
  rw [adCommutator_apply, blockDiag6_mul, blockDiag6_mul]; ext i j
  simp only [Matrix.sub_apply, blockDiag6, Matrix.of_apply, adCommutator_apply]
  split_ifs <;> ring

private theorem trace_blockDiag6 (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag6 B).trace = ∑ b : Fin 3, (B b).trace := by
  simp [Matrix.trace, Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_two,
    blockDiag6, blockIdx, localIdx]; ring

private theorem isLaxPairAt_blockDiag6 {L0 M0 L1 M1 L2 M2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {R : ℝ} (h0 : IsLaxPairAt L0 M0 R) (h1 : IsLaxPairAt L1 M1 R) (h2 : IsLaxPairAt L2 M2 R) :
    IsLaxPairAt (fun s ↦ blockDiag6 ![L0 s, L1 s, L2 s])
      (fun s ↦ blockDiag6 ![M0 s, M1 s, M2 s]) R := by
  rw [isLaxPairAt_iff, hasEntryDerivAt_iff, adCommutator_blockDiag6]
  have hb : ∀ b : Fin 3, IsLaxPairAt (fun s ↦ ![L0 s, L1 s, L2 s] b)
      (fun s ↦ ![M0 s, M1 s, M2 s] b) R := fun b ↦ match b with | 0 => h0 | 1 => h1 | 2 => h2
  intro i j; by_cases hij : blockIdx i = blockIdx j
  · have hbi := isLaxPairAt_iff.mp (hb (blockIdx i))
    rw [hasEntryDerivAt_iff] at hbi
    simpa [blockDiag6, hij] using hbi (localIdx i) (localIdx j)
  · simp [blockDiag6, hij, hasDerivAt_const]

end LimitHelpers

/-! ### 1. Limiting Case `h₁ = 0` and `6×6` Lax Pair -/

section LimitingH1Zero

/-- Coordinate change `(U, φ, ψ) ↦ (U + φ, U - φ - 2ψ, -U + φ + ψ)` for `h₁ = 0`. -/
noncomputable def oneScalarH1ZeroCoords (q : Config3) : Config3 :=
  mkConfig3 (q 0 + q 1) (q 0 - q 1 - 2 * q 2) (-q 0 + q 1 + q 2)

theorem oneScalarH1ZeroCoords_def (q : Config3) : oneScalarH1ZeroCoords q =
    mkConfig3 (q 0 + q 1) (q 0 - q 1 - 2 * q 2) (-q 0 + q 1 + q 2) := by rfl

private noncomputable def potH1Zero (Q₀ h₀ : ℝ) (q : Config3) : ℝ :=
  -(1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * q 0) + (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (-2 * q 1)

/-- Decoupled Lagrangian `L_{h₁=0}` in `(A_cal, B_cal, C_cal)` coordinates. -/
noncomputable def oneScalarH1ZeroLagrangian (Q₀ h₀ : ℝ) (x : Config3 × Config3) : ℝ :=
  (1 / 2 : ℝ) * ((x.2 0) ^ 2 - (x.2 1) ^ 2 + 2 * (x.2 2) ^ 2 +
    Q₀ ^ 2 * Real.exp (2 * x.1 0) - h₀ ^ 2 * Real.exp (-2 * x.1 1))

theorem oneScalarH1ZeroLagrangian_def (Q₀ h₀ : ℝ) (x : Config3 × Config3) :
    oneScalarH1ZeroLagrangian Q₀ h₀ x = (1 / 2 : ℝ) * ((x.2 0) ^ 2 - (x.2 1) ^ 2 +
      2 * (x.2 2) ^ 2 + Q₀ ^ 2 * Real.exp (2 * x.1 0) -
      h₀ ^ 2 * Real.exp (-2 * x.1 1)) := by rfl

/-- `L_{h₁=0}` matches `oneScalarRescaledLagrangian Q₀ h₀ 0` under `oneScalarH1ZeroCoords`. -/
theorem oneScalarH1ZeroLagrangian_comp (Q₀ h₀ : ℝ) (q v : Config3) :
    oneScalarH1ZeroLagrangian Q₀ h₀ (oneScalarH1ZeroCoords q, oneScalarH1ZeroCoords v) =
      oneScalarRescaledLagrangian Q₀ h₀ 0 (q, v) := by
  rw [oneScalarH1ZeroLagrangian_def, oneScalarRescaledLagrangian_def]
  simp only [oneScalarH1ZeroCoords_def, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
    zero_mul, add_zero]
  have e1 : Real.exp (2 * (q 0 + q 1)) = Real.exp (2 * q 0 + 2 * q 1) := by congr 1; ring
  have e2 : Real.exp (-2 * (q 0 - q 1 - 2 * q 2)) =
      Real.exp (-2 * q 0 + 4 * q 2) * (Real.exp (q 1)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

/-- Canonical momenta `(A', -B', 2 C')` of `oneScalarH1ZeroLagrangian`. -/
noncomputable def oneScalarH1ZeroMomentum (v : Config3) : Config3 :=
  mkConfig3 (v 0) (-v 1) (2 * v 2)

theorem oneScalarH1ZeroMomentum_def (v : Config3) :
    oneScalarH1ZeroMomentum v = mkConfig3 (v 0) (-v 1) (2 * v 2) := by rfl

/-- Inverse velocity `(P_A, -P_B, P_C / 2)` for `oneScalarH1ZeroLagrangian`. -/
noncomputable def oneScalarH1ZeroVelInv (p : Config3) : Config3 :=
  mkConfig3 (p 0) (-p 1) (p 2 / 2)

theorem oneScalarH1ZeroVelInv_def (p : Config3) :
    oneScalarH1ZeroVelInv p = mkConfig3 (p 0) (-p 1) (p 2 / 2) := by rfl

/-- Canonical Hamiltonian `H_{h₁=0}` of the decoupled `h₁ = 0` system. -/
noncomputable def oneScalarH1ZeroHamiltonian (Q₀ h₀ : ℝ) (z : Config3 × Config3) : ℝ :=
  (1 / 2 : ℝ) * ((z.2 0) ^ 2 - (z.2 1) ^ 2 + (1 / 2 : ℝ) * (z.2 2) ^ 2 -
    Q₀ ^ 2 * Real.exp (2 * z.1 0) + h₀ ^ 2 * Real.exp (-2 * z.1 1))

theorem oneScalarH1ZeroHamiltonian_def (Q₀ h₀ : ℝ) (z : Config3 × Config3) :
    oneScalarH1ZeroHamiltonian Q₀ h₀ z = (1 / 2 : ℝ) * ((z.2 0) ^ 2 - (z.2 1) ^ 2 +
      (1 / 2 : ℝ) * (z.2 2) ^ 2 - Q₀ ^ 2 * Real.exp (2 * z.1 0) +
      h₀ ^ 2 * Real.exp (-2 * z.1 1)) := by rfl

private theorem oneScalarH1ZeroHam_eq (Q₀ h₀ : ℝ) (w : Config3 × Config3) :
    oneScalarH1ZeroHamiltonian Q₀ h₀ w = diag3Ham 1 (-1) 2 (potH1Zero Q₀ h₀) w := by
  rw [oneScalarH1ZeroHamiltonian_def, diag3Ham, potH1Zero]; ring

private theorem oneScalarH1ZeroVelInv_eq (p : Config3) :
    oneScalarH1ZeroVelInv p = diag3Vel 1 (-1) 2 p := by
  rw [oneScalarH1ZeroVelInv_def, diag3Vel]; apply cfg3_ext <;> simp [div_neg]

/-- Legendre map of `oneScalarH1ZeroLagrangian`. -/
theorem linearLegendreMap_oneScalarH1ZeroLagrangian (Q₀ h₀ : ℝ) (q v : Config3) :
    linearLegendreMap (oneScalarH1ZeroLagrangian Q₀ h₀) (q, v) =
      (q, toDual ℝ Config3 (oneScalarH1ZeroMomentum v)) :=
  linearLegendreMap_diag3Lag 1 (-1) 2 (potH1Zero Q₀ h₀)
    (fun x ↦ by rw [oneScalarH1ZeroLagrangian_def, diag3Lag, potH1Zero]; ring)
    (fun u ↦ by rw [oneScalarH1ZeroMomentum_def, diag3Mom]; apply cfg3_ext <;> simp) q v

/-- `legendreHamiltonian` of `oneScalarH1ZeroLagrangian` equals `oneScalarH1ZeroHamiltonian`. -/
theorem legendreHamiltonian_oneScalarH1ZeroLagrangian (Q₀ h₀ : ℝ) (z : Config3 × Config3) :
    legendreHamiltonian (oneScalarH1ZeroLagrangian Q₀ h₀)
        (fun w ↦ oneScalarH1ZeroVelInv ((toDual ℝ Config3).symm w.2))
        (z.1, toDual ℝ Config3 z.2) = oneScalarH1ZeroHamiltonian Q₀ h₀ z :=
  legendreHamiltonian_diag3Lag 1 (-1) 2 one_ne_zero (by norm_num) (by norm_num) (potH1Zero Q₀ h₀)
    (fun x ↦ by rw [oneScalarH1ZeroLagrangian_def, diag3Lag, potH1Zero]; ring)
    (oneScalarH1ZeroHam_eq Q₀ h₀) oneScalarH1ZeroVelInv_eq z

private theorem hasFDerivAt_oneScalarH1ZeroHamiltonian (Q₀ h₀ : ℝ) (z : Config3 × Config3) :
    HasFDerivAt (oneScalarH1ZeroHamiltonian Q₀ h₀) ((innerSL ℝ (mkConfig3
      (-(Q₀ ^ 2 * Real.exp (2 * z.1 0))) (-(h₀ ^ 2 * Real.exp (-2 * z.1 1))) 0)).coprod
      (innerSL ℝ (oneScalarH1ZeroVelInv z.2))) z := by
  have q0 := hfd_coord 0 z.1; have q1 := hfd_coord 1 z.1
  exact hasFDerivAt_diag3Ham 1 (-1) 2 one_ne_zero (by norm_num) (by norm_num) (potH1Zero Q₀ h₀)
    (oneScalarH1ZeroHam_eq Q₀ h₀) oneScalarH1ZeroVelInv_eq
    ((((q0.const_mul 2).exp.const_mul (-(1 / 2 : ℝ) * Q₀ ^ 2)).add
      ((q1.const_mul (-2)).exp.const_mul ((1 / 2 : ℝ) * h₀ ^ 2))).congr_fderiv
      (clm_eq_innerSL fun δ ↦ by simp [coordProj_apply]; ring))

/-- Hamiltonian vector field of `oneScalarH1ZeroHamiltonian`. -/
theorem hamiltonianVectorField_oneScalarH1ZeroHamiltonian (Q₀ h₀ : ℝ) (z : Config3 × Config3) :
    (stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarH1ZeroHamiltonian Q₀ h₀) z =
      (oneScalarH1ZeroVelInv z.2,
        mkConfig3 (Q₀ ^ 2 * Real.exp (2 * z.1 0)) (h₀ ^ 2 * Real.exp (-2 * z.1 1)) 0) := by
  rw [stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_oneScalarH1ZeroHamiltonian Q₀ h₀ z),
    Prod.mk.injEq]
  exact ⟨rfl, cfg3_ext (by simp) (by simp) (by simp)⟩

private noncomputable def laxL0 (Q₀ a da : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![da, Q₀ ^ 2 * Real.exp (2 * a); -1, -da]

private noncomputable def laxM0 (Q₀ a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Q₀ ^ 2 * Real.exp (2 * a); 0, 0]

private noncomputable def laxL1 (h₀ b db : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h₀ * Real.exp (-b), db; -db, -(h₀ * Real.exp (-b))]

private noncomputable def laxM1 (h₀ b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(1 / 2 : ℝ) * h₀ * Real.exp (-b); -(1 / 2 : ℝ) * h₀ * Real.exp (-b), 0]

private noncomputable def laxL2 (dc : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt 2 * dc, 0; 0, -(Real.sqrt 2 * dc)]

/-- `6 × 6` Lax matrix `L` for the decoupled `h₁ = 0` one-scalar system. -/
noncomputable def oneScalarH1ZeroLaxL (Q₀ h₀ : ℝ) (q v : Config3) : Matrix (Fin 6) (Fin 6) ℝ :=
  blockDiag6 ![laxL0 Q₀ (q 0) (v 0), laxL1 h₀ (q 1) (v 1), laxL2 (v 2)]

theorem oneScalarH1ZeroLaxL_def (Q₀ h₀ : ℝ) (q v : Config3) :
    oneScalarH1ZeroLaxL Q₀ h₀ q v = Matrix.of
      ![![v 0, Q₀ ^ 2 * Real.exp (2 * q 0), 0, 0, 0, 0], ![-1, -(v 0), 0, 0, 0, 0],
        ![0, 0, h₀ * Real.exp (-q 1), v 1, 0, 0], ![0, 0, -(v 1), -(h₀ * Real.exp (-q 1)), 0, 0],
        ![0, 0, 0, 0, Real.sqrt 2 * v 2, 0], ![0, 0, 0, 0, 0, -(Real.sqrt 2 * v 2)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `6 × 6` Lax companion matrix `M` for the decoupled `h₁ = 0` one-scalar system. -/
noncomputable def oneScalarH1ZeroLaxM (Q₀ h₀ : ℝ) (q : Config3) : Matrix (Fin 6) (Fin 6) ℝ :=
  blockDiag6 ![laxM0 Q₀ (q 0), laxM1 h₀ (q 1), 0]

theorem oneScalarH1ZeroLaxM_def (Q₀ h₀ : ℝ) (q : Config3) :
    oneScalarH1ZeroLaxM Q₀ h₀ q = Matrix.of
      ![![0, Q₀ ^ 2 * Real.exp (2 * q 0), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, -(1 / 2 : ℝ) * h₀ * Real.exp (-q 1), 0, 0],
        ![0, 0, -(1 / 2 : ℝ) * h₀ * Real.exp (-q 1), 0, 0, 0],
        ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The `6 × 6` pair `(L, M)` satisfies `Matrix.IsLaxPairAt` along the `h₁ = 0` equations
of motion `A'' = Q₀² exp(2 A)`, `B'' = -h₀² exp(-2 B)`, `C'' = 0`. -/
theorem isLaxPairAt_oneScalarH1ZeroLax (Q₀ h₀ : ℝ) {q v : ℝ → Config3} {R : ℝ}
    (hq : HasDerivAt q (v R) R)
    (hv0 : HasDerivAt (fun s ↦ v s 0) (Q₀ ^ 2 * Real.exp (2 * q R 0)) R)
    (hv1 : HasDerivAt (fun s ↦ v s 1) (-(h₀ ^ 2 * Real.exp (-2 * q R 1))) R)
    (hv2 : HasDerivAt (fun s ↦ v s 2) 0 R) :
    IsLaxPairAt (fun s ↦ oneScalarH1ZeroLaxL Q₀ h₀ (q s) (v s))
      (fun s ↦ oneScalarH1ZeroLaxM Q₀ h₀ (q s)) R := by
  have hq0 : HasDerivAt (fun s ↦ q s 0) (v R 0) R := (hfd_coord 0 (q R)).comp_hasDerivAt R hq
  have hq1 : HasDerivAt (fun s ↦ q s 1) (v R 1) R := (hfd_coord 1 (q R)).comp_hasDerivAt R hq
  have he0 := (hq0.const_mul 2).exp.const_mul (Q₀ ^ 2)
  have he1 := hq1.fun_neg.exp.const_mul h₀
  have he : Real.exp (-(2 * q R 1)) = Real.exp (-q R 1) * Real.exp (-q R 1) := by
    rw [← Real.exp_add]; congr 1; ring
  change IsLaxPairAt
    (fun s ↦ blockDiag6 ![laxL0 Q₀ (q s 0) (v s 0), laxL1 h₀ (q s 1) (v s 1), laxL2 (v s 2)])
    (fun s ↦ blockDiag6 ![laxM0 Q₀ (q s 0), laxM1 h₀ (q s 1), 0]) R
  refine isLaxPairAt_blockDiag6 ?_ ?_ ?_ <;>
    rw [isLaxPairAt_iff, hasEntryDerivAt_iff] <;> intro i j
  · have hc : adCommutator (laxL0 Q₀ (q R 0) (v R 0)) (laxM0 Q₀ (q R 0)) i j =
        ![![Q₀ ^ 2 * Real.exp (2 * q R 0), 2 * v R 0 * Q₀ ^ 2 * Real.exp (2 * q R 0)],
          ![0, -(Q₀ ^ 2 * Real.exp (2 * q R 0))]] i j := by
      rw [adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      (fin_cases i <;> fin_cases j <;> simp [laxL0, laxM0]); ring
    rw [hc]; fin_cases i <;> fin_cases j <;> dsimp [laxL0]
    exacts [hv0, he0.congr_deriv (by ring), hasDerivAt_const R (-1), hv0.fun_neg]
  · have hc : adCommutator (laxL1 h₀ (q R 1) (v R 1)) (laxM1 h₀ (q R 1)) i j =
        ![![-(h₀ * v R 1 * Real.exp (-q R 1)), -(h₀ ^ 2 * Real.exp (-2 * q R 1))],
          ![h₀ ^ 2 * Real.exp (-2 * q R 1), h₀ * v R 1 * Real.exp (-q R 1)]] i j := by
      rw [adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [laxL1, laxM1, he] <;> ring
    rw [hc]; fin_cases i <;> fin_cases j <;> dsimp [laxL1]
    exacts [he1.congr_deriv (by ring), hv1,
      hv1.fun_neg.congr_deriv (neg_neg _), he1.fun_neg.congr_deriv (by ring)]
  · rw [adCommutator_apply, mul_zero, zero_mul, sub_self]
    fin_cases i <;> fin_cases j <;> dsimp [laxL2]
    exacts [(hv2.const_mul (Real.sqrt 2)).congr_deriv (mul_zero _), hasDerivAt_const R 0,
      hasDerivAt_const R 0, ((hv2.const_mul (Real.sqrt 2)).fun_neg).congr_deriv (by ring)]

/-- `6 × 6` Lax equation deduced directly from Hamilton's equations for `H_{h₁=0}`. -/
theorem isLaxPairAt_oneScalarH1ZeroLax_of_hamiltonian (Q₀ h₀ : ℝ)
    {γ : ℝ → Config3 × Config3} {R : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarH1ZeroHamiltonian Q₀ h₀) (γ R)) R) :
    IsLaxPairAt (fun s ↦ oneScalarH1ZeroLaxL Q₀ h₀ (γ s).1 (oneScalarH1ZeroVelInv (γ s).2))
      (fun s ↦ oneScalarH1ZeroLaxM Q₀ h₀ (γ s).1) R := by
  rw [hamiltonianVectorField_oneScalarH1ZeroHamiltonian] at hγ
  have hd (i : Fin 3) (d : ℝ) (hi : mkConfig3 (Q₀ ^ 2 * Real.exp (2 * (γ R).1 0))
      (h₀ ^ 2 * Real.exp (-2 * (γ R).1 1)) 0 i = d) : HasDerivAt (fun s ↦ (γ s).2 i) d R := by
    simpa only [Function.comp_def, coordProj_apply, hi] using
      (hfd_coord i (γ R).2).comp_hasDerivAt R hγ.snd
  exact isLaxPairAt_oneScalarH1ZeroLax Q₀ h₀ hγ.fst
    (by simpa only [oneScalarH1ZeroVelInv_def, mkConfig3_zero] using
      hd 0 _ (mkConfig3_zero _ _ _))
    (by simpa only [oneScalarH1ZeroVelInv_def, mkConfig3_one] using
      (hd 1 _ (mkConfig3_one _ _ _)).fun_neg)
    (by simpa only [oneScalarH1ZeroVelInv_def, mkConfig3_two] using
      ((hd 2 _ (mkConfig3_two _ _ _)).div_const 2).congr_deriv (zero_div 2))

/-- Trace identity `Tr(L²) = 4 H_{h₁=0}` for the `6 × 6` Lax matrix. -/
theorem trace_sq_oneScalarH1ZeroLaxL (Q₀ h₀ : ℝ) (q p : Config3) :
    ((oneScalarH1ZeroLaxL Q₀ h₀ q (oneScalarH1ZeroVelInv p)) ^ 2).trace =
      4 * oneScalarH1ZeroHamiltonian Q₀ h₀ (q, p) := by
  rw [show oneScalarH1ZeroLaxL Q₀ h₀ q (oneScalarH1ZeroVelInv p) =
      blockDiag6 ![laxL0 Q₀ (q 0) (p 0), laxL1 h₀ (q 1) (-p 1), laxL2 (p 2 / 2)] by
        simp only [oneScalarH1ZeroLaxL, oneScalarH1ZeroVelInv_def, mkConfig3_zero, mkConfig3_one,
          mkConfig3_two],
    sq, blockDiag6_mul, trace_blockDiag6, Fin.sum_univ_three, oneScalarH1ZeroHamiltonian_def]
  change (laxL0 Q₀ (q 0) (p 0) * laxL0 Q₀ (q 0) (p 0)).trace +
    (laxL1 h₀ (q 1) (-p 1) * laxL1 h₀ (q 1) (-p 1)).trace +
    (laxL2 (p 2 / 2) * laxL2 (p 2 / 2)).trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, laxL0, laxL1,
    laxL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have he : Real.exp (-q 1) * Real.exp (-q 1) = Real.exp (-2 * q 1) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination ((p 2) ^ 2 / 2) * hsq2 + (2 * h₀ ^ 2) * he

/-- Third conserved current `J₃ = P_A² - Q₀² exp(2 A)` for the `h₁ = 0` limiting case. -/
noncomputable def oneScalarH1ZeroJ3 (Q₀ : ℝ) (z : Config3 × Config3) : ℝ :=
  (z.2 0) ^ 2 - Q₀ ^ 2 * Real.exp (2 * z.1 0)

theorem oneScalarH1ZeroJ3_def (Q₀ : ℝ) (z : Config3 × Config3) :
    oneScalarH1ZeroJ3 Q₀ z = (z.2 0) ^ 2 - Q₀ ^ 2 * Real.exp (2 * z.1 0) := by rfl

private theorem hasFDerivAt_oneScalarH1ZeroJ3 (Q₀ : ℝ) (z : Config3 × Config3) :
    HasFDerivAt (oneScalarH1ZeroJ3 Q₀) ((innerSL ℝ (mkConfig3
      (-2 * Q₀ ^ 2 * Real.exp (2 * z.1 0)) 0 0)).coprod
      (innerSL ℝ (mkConfig3 (2 * z.2 0) 0 0))) z := by
  rw [show oneScalarH1ZeroJ3 Q₀ = fun w ↦ (w.2 0) ^ 2 - Q₀ ^ 2 * Real.exp (2 * w.1 0)
    from funext (oneScalarH1ZeroJ3_def Q₀)]
  exact (((hfd_snd 0 z).pow 2).sub
    (((hfd_fst 0 z).const_mul 2).exp.const_mul (Q₀ ^ 2))).congr_fderiv
    (clm_pair_eq_coprod fun p q ↦ by simp [coordProj_apply]; ring)

/-- Mutual Poisson commutativity and on-shell conservation of `(J₁, J₂, J₃)` for `h₁ = 0`. -/
theorem oneScalarH1Zero_commuting_currents (Q₀ h₀ : ℝ) {γ : ℝ → Config3 × Config3} {R : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarH1ZeroHamiltonian Q₀ h₀) (γ R)) R) :
    HasDerivAt (fun s ↦ oneScalarH1ZeroHamiltonian Q₀ h₀ (γ s)) 0 R ∧
      HasDerivAt (fun s ↦ (γ s).2 2) 0 R ∧ HasDerivAt (fun s ↦ oneScalarH1ZeroJ3 Q₀ (γ s)) 0 R ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarH1ZeroHamiltonian Q₀ h₀) (fun w ↦ w.2 2) (γ R) = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarH1ZeroHamiltonian Q₀ h₀) (oneScalarH1ZeroJ3 Q₀) (γ R) = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 2) (oneScalarH1ZeroJ3 Q₀) (γ R) = 0 := by
  have hH := hasFDerivAt_oneScalarH1ZeroHamiltonian Q₀ h₀ (γ R)
  have h2 := hfd_snd_proj 2 (γ R); have h3 := hasFDerivAt_oneScalarH1ZeroJ3 Q₀ (γ R)
  have pb12 : (stdSymplecticForm (V := Config3)).poissonBracket
      (oneScalarH1ZeroHamiltonian Q₀ h₀) (fun w ↦ w.2 2) (γ R) = 0 := by
    rw [stdSymplecticForm_poissonBracket hH h2, inner_basis3, inner_zero_right]; simp
  have pb13 : (stdSymplecticForm (V := Config3)).poissonBracket
      (oneScalarH1ZeroHamiltonian Q₀ h₀) (oneScalarH1ZeroJ3 Q₀) (γ R) = 0 := by
    rw [stdSymplecticForm_poissonBracket hH h3, inner_eq_sum, inner_eq_sum]
    simp [oneScalarH1ZeroVelInv_def]; ring
  have pb23 : (stdSymplecticForm (V := Config3)).poissonBracket
      (fun w ↦ w.2 2) (oneScalarH1ZeroJ3 Q₀) (γ R) = 0 := by
    rw [stdSymplecticForm_poissonBracket h2 h3, inner_zero_left, inner_basis3_left]; simp
  exact ⟨hasDerivAt_comp_ham hH hγ (SymplecticForm.poissonBracket_self _ _ _),
    hasDerivAt_comp_ham h2 hγ (by rw [← SymplecticForm.neg_poissonBracket, pb12, neg_zero]),
    hasDerivAt_comp_ham h3 hγ (by rw [← SymplecticForm.neg_poissonBracket, pb13, neg_zero]),
    pb12, pb13, pb23⟩

/-- Linear independence of `(dH, dP_C, dJ₃)` in the `h₁ = 0` limit when `P_B ≠ 0` and
`(P_A, Q₀² exp(2 A)) ≠ (0, 0)`. -/
theorem linearIndependent_oneScalarH1Zero_currents (Q₀ h₀ : ℝ) {z : Config3 × Config3}
    (hz₁ : z.2 1 ≠ 0) (h0 : z.2 0 ≠ 0 ∨ Q₀ ^ 2 * Real.exp (2 * z.1 0) ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (oneScalarH1ZeroHamiltonian Q₀ h₀) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 2) z,
        fderiv ℝ (oneScalarH1ZeroJ3 Q₀) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  rw [(hasFDerivAt_oneScalarH1ZeroHamiltonian Q₀ h₀ z).fderiv, (hfd_snd_proj 2 z).fderiv,
    (hasFDerivAt_oneScalarH1ZeroJ3 Q₀ z).fderiv] at hc
  have hc0 : c 0 = 0 := by
    have h0' := DFunLike.congr_fun hc ((0 : Config3), mkConfig3 0 1 0)
    simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply, smul_eq_mul,
      innerSL_apply_apply, inner_zero_left, inner_eq_sum, oneScalarH1ZeroVelInv_def, basis3,
      mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply, mul_zero, mul_one,
      add_zero, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_right (neg_ne_zero.mpr hz₁)
  have hc1 : c 1 = 0 := by
    have h1' := DFunLike.congr_fun hc ((0 : Config3), mkConfig3 0 0 1)
    simp only [hc0, zero_smul, zero_add, add_apply, smul_apply, zero_apply,
      ContinuousLinearMap.coprod_apply, smul_eq_mul, innerSL_apply_apply, inner_zero_left,
      inner_eq_sum, basis3, mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply,
      mul_zero, mul_one, add_zero] at h1'
    exact h1'
  have hc2 : c 2 = 0 := by
    rcases h0 with hPA | hQ
    · have h2' := DFunLike.congr_fun hc ((0 : Config3), mkConfig3 1 0 0)
      simp only [hc0, hc1, zero_smul, zero_add, smul_apply, zero_apply,
        ContinuousLinearMap.coprod_apply, smul_eq_mul, innerSL_apply_apply, inner_eq_sum,
        mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply, mul_zero, mul_one,
        add_zero] at h2'
      exact (mul_eq_zero.mp h2').resolve_right (mul_ne_zero two_ne_zero hPA)
    · have h2' := DFunLike.congr_fun hc (mkConfig3 1 0 0, (0 : Config3))
      simp only [hc0, hc1, zero_smul, zero_add, smul_apply, zero_apply,
        ContinuousLinearMap.coprod_apply, smul_eq_mul, innerSL_apply_apply, inner_eq_sum,
        mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply, mul_zero, mul_one,
        add_zero] at h2'
      have hne : -2 * Q₀ ^ 2 * Real.exp (2 * z.1 0) ≠ 0 := by
        rw [show -2 * Q₀ ^ 2 * Real.exp (2 * z.1 0) = -2 * (Q₀ ^ 2 * Real.exp (2 * z.1 0)) by ring]
        exact mul_ne_zero (by norm_num) hQ
      exact (mul_eq_zero.mp h2').resolve_right hne
  fin_cases i <;> assumption

end LimitingH1Zero

/-! ### 2. Limiting Case `h₀ = 0` -/

section LimitingH0Zero

/-- Coordinate change `(U, φ, ψ) ↦ (U + φ, U - φ, ψ)` for `h₀ = 0`. -/
noncomputable def oneScalarH0ZeroCoords (q : Config3) : Config3 :=
  mkConfig3 (q 0 + q 1) (q 0 - q 1) (q 2)

theorem oneScalarH0ZeroCoords_def (q : Config3) :
    oneScalarH0ZeroCoords q = mkConfig3 (q 0 + q 1) (q 0 - q 1) (q 2) := by rfl

private noncomputable def potH0Zero (Q₀ h₁ : ℝ) (q : Config3) : ℝ :=
  -(1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * q 0) +
    (1 / 2 : ℝ) * h₁ ^ 2 * Real.exp (-2 * q 0 + 4 * q 2)

private theorem hasFDerivAt_potH0Zero (Q₀ h₁ : ℝ) (q : Config3) :
    HasFDerivAt (potH0Zero Q₀ h₁) (innerSL ℝ (mkConfig3
      (-(Q₀ ^ 2 * Real.exp (2 * q 0) + h₁ ^ 2 * Real.exp (-2 * q 0 + 4 * q 2)))
      0 (2 * h₁ ^ 2 * Real.exp (-2 * q 0 + 4 * q 2)))) q := by
  have q0 := hfd_coord 0 q; have q2 := hfd_coord 2 q
  refine (((q0.const_mul 2).exp.const_mul (-(1 / 2 : ℝ) * Q₀ ^ 2)).add
    (((q0.const_mul (-2)).add (q2.const_mul 4)).exp.const_mul
      ((1 / 2 : ℝ) * h₁ ^ 2))).congr_fderiv (clm_eq_innerSL fun δ ↦ ?_)
  simp only [coordProj_apply, _root_.add_apply, _root_.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show -2 * q 0 + 4 * q 2 = -(2 * q 0) + 4 * q 2 by ring]; ring

/-- Lagrangian `L_{h₀=0}` in `(A_cal, B_tilde, ψ)` coordinates. -/
noncomputable def oneScalarH0ZeroLagrangian (Q₀ h₁ : ℝ) (x : Config3 × Config3) : ℝ :=
  (1 / 2 : ℝ) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 - 2 * (x.2 2) ^ 2 +
    Q₀ ^ 2 * Real.exp (2 * x.1 0) - h₁ ^ 2 * Real.exp (-2 * x.1 0 + 4 * x.1 2))

theorem oneScalarH0ZeroLagrangian_def (Q₀ h₁ : ℝ) (x : Config3 × Config3) :
    oneScalarH0ZeroLagrangian Q₀ h₁ x = (1 / 2 : ℝ) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 -
      2 * (x.2 2) ^ 2 + Q₀ ^ 2 * Real.exp (2 * x.1 0) -
      h₁ ^ 2 * Real.exp (-2 * x.1 0 + 4 * x.1 2)) := by rfl

/-- `L_{h₀=0}` matches `oneScalarRescaledLagrangian Q₀ 0 h₁` under `oneScalarH0ZeroCoords`. -/
theorem oneScalarH0ZeroLagrangian_comp (Q₀ h₁ : ℝ) (q v : Config3) :
    oneScalarH0ZeroLagrangian Q₀ h₁ (oneScalarH0ZeroCoords q, oneScalarH0ZeroCoords v) =
      oneScalarRescaledLagrangian Q₀ 0 h₁ (q, v) := by
  rw [oneScalarH0ZeroLagrangian_def, oneScalarRescaledLagrangian_def]
  simp only [oneScalarH0ZeroCoords_def, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
    zero_mul, zero_add]
  have e1 : Real.exp (2 * (q 0 + q 1)) = Real.exp (2 * q 0 + 2 * q 1) := by congr 1; ring
  have e2 : Real.exp (-2 * (q 0 + q 1) + 4 * q 2) =
      Real.exp (-2 * q 0 + 4 * q 2) * (Real.exp (-q 1)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

/-- Canonical momenta `(A', B_tilde', -2 ψ')` for `oneScalarH0ZeroLagrangian`. -/
noncomputable def oneScalarH0ZeroMomentum (v : Config3) : Config3 :=
  mkConfig3 (v 0) (v 1) (-2 * v 2)

theorem oneScalarH0ZeroMomentum_def (v : Config3) :
    oneScalarH0ZeroMomentum v = mkConfig3 (v 0) (v 1) (-2 * v 2) := by rfl

/-- Inverse velocity `(P_A, P_{B_tilde}, -P_ψ / 2)` for `oneScalarH0ZeroLagrangian`. -/
noncomputable def oneScalarH0ZeroVelInv (p : Config3) : Config3 :=
  mkConfig3 (p 0) (p 1) (-p 2 / 2)

theorem oneScalarH0ZeroVelInv_def (p : Config3) :
    oneScalarH0ZeroVelInv p = mkConfig3 (p 0) (p 1) (-p 2 / 2) := by rfl

/-- Canonical Hamiltonian `H_{h₀=0}` for the `h₀ = 0` limiting case. -/
noncomputable def oneScalarH0ZeroHamiltonian (Q₀ h₁ : ℝ) (z : Config3 × Config3) : ℝ :=
  (1 / 2 : ℝ) * ((z.2 0) ^ 2 + (z.2 1) ^ 2 - (1 / 2 : ℝ) * (z.2 2) ^ 2 -
    Q₀ ^ 2 * Real.exp (2 * z.1 0) + h₁ ^ 2 * Real.exp (-2 * z.1 0 + 4 * z.1 2))

theorem oneScalarH0ZeroHamiltonian_def (Q₀ h₁ : ℝ) (z : Config3 × Config3) :
    oneScalarH0ZeroHamiltonian Q₀ h₁ z = (1 / 2 : ℝ) * ((z.2 0) ^ 2 + (z.2 1) ^ 2 -
      (1 / 2 : ℝ) * (z.2 2) ^ 2 - Q₀ ^ 2 * Real.exp (2 * z.1 0) +
      h₁ ^ 2 * Real.exp (-2 * z.1 0 + 4 * z.1 2)) := by rfl

/-- Legendre map of `oneScalarH0ZeroLagrangian`. -/
theorem linearLegendreMap_oneScalarH0ZeroLagrangian (Q₀ h₁ : ℝ) (q v : Config3) :
    linearLegendreMap (oneScalarH0ZeroLagrangian Q₀ h₁) (q, v) =
      (q, toDual ℝ Config3 (oneScalarH0ZeroMomentum v)) :=
  linearLegendreMap_diag3Lag 1 1 (-2) (potH0Zero Q₀ h₁)
    (fun x ↦ by rw [oneScalarH0ZeroLagrangian_def, diag3Lag, potH0Zero]; ring)
    (fun u ↦ by rw [oneScalarH0ZeroMomentum_def, diag3Mom]; apply cfg3_ext <;> simp) q v

/-- `legendreHamiltonian` of `oneScalarH0ZeroLagrangian` equals `oneScalarH0ZeroHamiltonian`. -/
theorem legendreHamiltonian_oneScalarH0ZeroLagrangian (Q₀ h₁ : ℝ) (z : Config3 × Config3) :
    legendreHamiltonian (oneScalarH0ZeroLagrangian Q₀ h₁)
        (fun w ↦ oneScalarH0ZeroVelInv ((toDual ℝ Config3).symm w.2))
        (z.1, toDual ℝ Config3 z.2) = oneScalarH0ZeroHamiltonian Q₀ h₁ z :=
  legendreHamiltonian_diag3Lag 1 1 (-2) one_ne_zero one_ne_zero (by norm_num) (potH0Zero Q₀ h₁)
    (fun x ↦ by rw [oneScalarH0ZeroLagrangian_def, diag3Lag, potH0Zero]; ring)
    (fun w ↦ by rw [oneScalarH0ZeroHamiltonian_def, diag3Ham, potH0Zero]; ring)
    (fun p ↦ by rw [oneScalarH0ZeroVelInv_def, diag3Vel]; apply cfg3_ext <;> simp; ring) z

/-- Non-local conserved current `J₃` for the `h₀ = 0` limiting case. -/
noncomputable def oneScalarH0ZeroJ3 (Q₀ h₁ : ℝ) (γ : ℝ → Config3 × Config3) (R₀ R : ℝ) : ℝ :=
  (γ R).2 0 - ∫ s in R₀..R,
    (Q₀ ^ 2 * Real.exp (2 * (γ s).1 0) + h₁ ^ 2 * Real.exp (-2 * (γ s).1 0 + 4 * (γ s).1 2))

theorem oneScalarH0ZeroJ3_def (Q₀ h₁ : ℝ) (γ : ℝ → Config3 × Config3) (R₀ R : ℝ) :
    oneScalarH0ZeroJ3 Q₀ h₁ γ R₀ R = (γ R).2 0 - ∫ s in R₀..R,
      (Q₀ ^ 2 * Real.exp (2 * (γ s).1 0) +
        h₁ ^ 2 * Real.exp (-2 * (γ s).1 0 + 4 * (γ s).1 2)) := by rfl

/-- Conservation and Poisson-bracket structure of `(J₁, J₂, J₃)` for `h₀ = 0`. -/
theorem oneScalarH0Zero_currents (Q₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hγ : ∀ s ∈ U, HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarH0ZeroHamiltonian Q₀ h₁) (γ s)) s)
    {R₀ R : ℝ} (hR₀ : R₀ ∈ U) (hR : R ∈ U) :
    HasDerivAt (fun s ↦ oneScalarH0ZeroHamiltonian Q₀ h₁ (γ s)) 0 R ∧
      HasDerivAt (fun s ↦ (γ s).2 1) 0 R ∧ HasDerivAt (oneScalarH0ZeroJ3 Q₀ h₁ γ R₀) 0 R ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarH0ZeroHamiltonian Q₀ h₁) (fun w ↦ w.2 1) (γ R) = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 1) (fun w ↦ w.2 0) (γ R) = 0 := by
  have hfc : Continuous (fun q : Config3 ↦
      Q₀ ^ 2 * Real.exp (2 * q 0) + h₁ ^ 2 * Real.exp (-2 * q 0 + 4 * q 2)) :=
    (continuous_const.mul (Real.continuous_exp.comp ((coordProj 0).continuous.const_mul 2))).add
      (continuous_const.mul (Real.continuous_exp.comp
        (((coordProj 0).continuous.const_mul (-2)).add
          ((coordProj 2).continuous.const_mul 4))))
  rw [show oneScalarH0ZeroJ3 Q₀ h₁ γ R₀ = fun s ↦ (γ s).2 0 - 1 * ∫ u in R₀..s,
    (Q₀ ^ 2 * Real.exp (2 * (γ u).1 0) + h₁ ^ 2 * Real.exp (-2 * (γ u).1 0 + 4 * (γ u).1 2))
    from funext fun s ↦ by rw [oneScalarH0ZeroJ3_def, one_mul]]
  exact diag3_cyclic_currents 1 1 (-2) one_ne_zero one_ne_zero (by norm_num) (potH0Zero Q₀ h₁)
    (hasFDerivAt_potH0Zero Q₀ h₁) (oneScalarH0ZeroHamiltonian Q₀ h₁) oneScalarH0ZeroVelInv
    (fun w ↦ by rw [oneScalarH0ZeroHamiltonian_def, diag3Ham, potH0Zero]; ring)
    (fun p ↦ by rw [oneScalarH0ZeroVelInv_def, diag3Vel]; apply cfg3_ext <;> simp; ring)
    _ hfc γ hU hconv hγ 1 0 (fun _ ↦ by simp) 1 (fun q ↦ by simp [mkConfig3_zero]) hR₀ hR

/-- Correspondence between `J₂ = B_tilde'` (with `R`-derivative `exp(2ψ) v`) and `-P_C`. -/
theorem oneScalarH0ZeroJ2_eq_neg_PC (q v : Config3) :
    Real.exp (2 * q 2) * oneScalarH0ZeroCoords v 1 =
      -oneScalarMomentum (oneScalarToABC q) (oneScalarToABCVelocity q v) 2 := by
  simp only [oneScalarH0ZeroCoords_def, mkConfig3_one, oneScalarMomentum_two, oneScalarToABC_zero,
    oneScalarToABC_one, oneScalarToABCVelocity_zero, oneScalarToABCVelocity_one,
    oneScalarToABCVelocity_two]
  have hAB : Real.exp (q 0 + q 1 + q 2) * Real.exp (-q 0 - q 1 + q 2) =
      Real.exp (2 * q 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [mul_right_comm (Real.exp (q 0 + q 1 + q 2)), hAB, ← mul_assoc, hAB]; ring

/-- Vanishing Poisson bracket of `J₂ = P_{B_tilde}` with the integrand of `J₃` in the
`h₀ = 0` limit, confirming `{J₂, J₃} = 0` including the integral term. -/
theorem poissonBracket_oneScalarH0Zero_J2_integrand (Q₀ h₁ : ℝ) (z : Config3 × Config3) :
    (stdSymplecticForm (V := Config3)).poissonBracket (fun w ↦ w.2 1)
        (fun w ↦ Q₀ ^ 2 * Real.exp (2 * w.1 0) + h₁ ^ 2 * Real.exp (-2 * w.1 0 + 4 * w.1 2))
        z = 0 :=
  poissonBracket_momCoord_const_dir 1 _ z fun t ↦ by simp [basis3]

/-- Linear independence of the differentials `(dH_{h₀=0}, dJ₂, d(P_A + Φ(A, ψ)))` whenever
`P_ψ ≠ 0`. -/
theorem linearIndependent_oneScalarH0Zero_currents (Q₀ h₁ : ℝ) (Φ : ℝ × ℝ → ℝ)
    {z : Config3 × Config3} (hΦ : DifferentiableAt ℝ Φ (z.1 0, z.1 2)) (hz₂ : z.2 2 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (oneScalarH0ZeroHamiltonian Q₀ h₁) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 1) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 0 + Φ (w.1 0, w.1 2)) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hd1 := (hasFDerivAt_diag3Ham 1 1 (-2) one_ne_zero one_ne_zero (by norm_num)
    (potH0Zero Q₀ h₁) (H := oneScalarH0ZeroHamiltonian Q₀ h₁) (vel := oneScalarH0ZeroVelInv)
    (fun w ↦ by rw [oneScalarH0ZeroHamiltonian_def, diag3Ham, potH0Zero]; ring)
    (fun p ↦ by rw [oneScalarH0ZeroVelInv_def, diag3Vel]; apply cfg3_ext <;> simp; ring)
    (hasFDerivAt_potH0Zero Q₀ h₁ z.1)).fderiv
  have hd2 := (hfd_snd_proj 1 z).fderiv
  have hPhi : HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 0 + Φ (w.1 0, w.1 2))
      (((innerSL ℝ (0 : Config3)).coprod (innerSL ℝ (basis3 0))) +
        (fderiv ℝ Φ (z.1 0, z.1 2)).comp
          (((coordProj 0).comp (.fst ℝ Config3 Config3)).prod
            ((coordProj 2).comp (.fst ℝ Config3 Config3)))) z :=
    (hfd_snd_proj 0 z).add (hΦ.hasFDerivAt.comp z ((hfd_fst 0 z).prodMk (hfd_fst 2 z)))
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have eval_mom (v : Config3) :
      c 0 * (z.2 0 * v 0 + z.2 1 * v 1 + (-z.2 2 / 2) * v 2) + c 1 * v 1 + c 2 * v 0 = 0 := by
    have h0 := DFunLike.congr_fun hc ((0 : Config3), v)
    rw [hd1, hd2, hPhi.fderiv] at h0
    simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, innerSL_apply_apply, inner_zero_left, inner_eq_sum, oneScalarH0ZeroVelInv_def,
      basis3, mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply, coordProj_apply,
      mul_zero, add_zero, zero_add] at h0
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h0
    linarith
  have hc0 : c 0 = 0 := by
    have h0' := eval_mom (mkConfig3 0 0 1)
    simp only [mkConfig3_zero, mkConfig3_one, mkConfig3_two, mul_zero, mul_one, zero_add,
      add_zero] at h0'
    exact (mul_eq_zero.mp h0').resolve_right (div_ne_zero (neg_ne_zero.mpr hz₂) two_ne_zero)
  have hc1 : c 1 = 0 := by
    have h1' := eval_mom (mkConfig3 0 1 0)
    simp only [hc0, zero_mul, zero_add, mkConfig3_zero, mkConfig3_one, mkConfig3_two, mul_one,
      mul_zero, add_zero] at h1'
    exact h1'
  have hc2 : c 2 = 0 := by
    have h2' := eval_mom (mkConfig3 1 0 0)
    simp only [hc0, hc1, zero_mul, zero_add, mkConfig3_zero, mkConfig3_one, mkConfig3_two, mul_one,
      mul_zero, add_zero] at h2'
    exact h2'
  fin_cases i <;> assumption

end LimitingH0Zero

/-! ### 3. Limiting Case `Q₀ = 0` and Erratum #3 -/

section LimitingQ0Zero

/-- Coordinate change `(U, φ, ψ) ↦ (2 U - ψ, U - 2 ψ, φ)` for `Q₀ = 0`. -/
noncomputable def oneScalarQ0ZeroCoords (q : Config3) : Config3 :=
  mkConfig3 (2 * q 0 - q 2) (q 0 - 2 * q 2) (q 1)

theorem oneScalarQ0ZeroCoords_def (q : Config3) :
    oneScalarQ0ZeroCoords q = mkConfig3 (2 * q 0 - q 2) (q 0 - 2 * q 2) (q 1) := by rfl

private noncomputable def potQ0Zero (h₀ h₁ : ℝ) (q : Config3) : ℝ :=
  Real.exp (-2 * q 1) *
    (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (q 2) + h₁ * Real.exp (-(q 2))) ^ 2)

private noncomputable def gradQ0Zero (h₀ h₁ : ℝ) (q : Config3) : Config3 :=
  mkConfig3 0 (-2 * Real.exp (-2 * q 1) *
    (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (q 2) + h₁ * Real.exp (-(q 2))) ^ 2))
    (Real.exp (-2 * q 1) * (h₀ * Real.exp (q 2) + h₁ * Real.exp (-(q 2))) *
      (h₀ * Real.exp (q 2) - h₁ * Real.exp (-(q 2))))

private theorem hasFDerivAt_potQ0Zero (h₀ h₁ : ℝ) (q : Config3) :
    HasFDerivAt (potQ0Zero h₀ h₁) (innerSL ℝ (gradQ0Zero h₀ h₁ q)) q := by
  have q1 := hfd_coord 1 q; have q2 := hfd_coord 2 q
  have hpot := ((((q2.exp.const_mul h₀).add (q2.neg.exp.const_mul h₁)).pow 2).const_mul
    (1 / 2 : ℝ)).const_add (h₀ * h₁)
  rw [gradQ0Zero]
  refine ((q1.const_mul (-2)).exp.mul hpot).congr_fderiv (clm_eq_innerSL fun δ ↦ ?_)
  simp only [coordProj_apply, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, two_nsmul]; ring

/-- Lagrangian `L_{Q₀=0}` in `(A_hat, B_hat, φ)` coordinates. -/
noncomputable def oneScalarQ0ZeroLagrangian (h₀ h₁ : ℝ) (x : Config3 × Config3) : ℝ :=
  (1 / 3 : ℝ) * (x.2 0) ^ 2 - (1 / 3 : ℝ) * (x.2 1) ^ 2 + (x.2 2) ^ 2 -
    Real.exp (-2 * x.1 1) *
      (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (x.1 2) + h₁ * Real.exp (-(x.1 2))) ^ 2)

theorem oneScalarQ0ZeroLagrangian_def (h₀ h₁ : ℝ) (x : Config3 × Config3) :
    oneScalarQ0ZeroLagrangian h₀ h₁ x =
      (1 / 3 : ℝ) * (x.2 0) ^ 2 - (1 / 3 : ℝ) * (x.2 1) ^ 2 + (x.2 2) ^ 2 -
        Real.exp (-2 * x.1 1) * (h₀ * h₁ +
          (1 / 2 : ℝ) * (h₀ * Real.exp (x.1 2) + h₁ * Real.exp (-(x.1 2))) ^ 2) := by rfl

/-- `L_{Q₀=0}` matches `oneScalarRescaledLagrangian 0 h₀ h₁` under `oneScalarQ0ZeroCoords`. -/
theorem oneScalarQ0ZeroLagrangian_comp (h₀ h₁ : ℝ) (q v : Config3) :
    oneScalarQ0ZeroLagrangian h₀ h₁ (oneScalarQ0ZeroCoords q, oneScalarQ0ZeroCoords v) =
      oneScalarRescaledLagrangian 0 h₀ h₁ (q, v) := by
  rw [oneScalarQ0ZeroLagrangian_def, oneScalarRescaledLagrangian_def]
  simp only [oneScalarQ0ZeroCoords_def, mkConfig3_zero, mkConfig3_one, mkConfig3_two,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
  rw [show -2 * (q 0 - 2 * q 2) = -2 * q 0 + 4 * q 2 by ring]; ring

/-- Canonical momenta `((2/3) A_hat', -(2/3) B_hat', 2 φ')` for `oneScalarQ0ZeroLagrangian`. -/
noncomputable def oneScalarQ0ZeroMomentum (v : Config3) : Config3 :=
  mkConfig3 ((2 / 3 : ℝ) * v 0) (-(2 / 3 : ℝ) * v 1) (2 * v 2)

theorem oneScalarQ0ZeroMomentum_def (v : Config3) : oneScalarQ0ZeroMomentum v =
    mkConfig3 ((2 / 3 : ℝ) * v 0) (-(2 / 3 : ℝ) * v 1) (2 * v 2) := by rfl

/-- Inverse velocity `((3/2) P_{A_hat}, -(3/2) P_{B_hat}, P_φ / 2)` for `L_{Q₀=0}`. -/
noncomputable def oneScalarQ0ZeroVelInv (p : Config3) : Config3 :=
  mkConfig3 ((3 / 2 : ℝ) * p 0) (-(3 / 2 : ℝ) * p 1) (p 2 / 2)

theorem oneScalarQ0ZeroVelInv_def (p : Config3) : oneScalarQ0ZeroVelInv p =
    mkConfig3 ((3 / 2 : ℝ) * p 0) (-(3 / 2 : ℝ) * p 1) (p 2 / 2) := by rfl

/-- Canonical Hamiltonian `H_{Q₀=0}` for the `Q₀ = 0` limiting case. -/
noncomputable def oneScalarQ0ZeroHamiltonian (h₀ h₁ : ℝ) (z : Config3 × Config3) : ℝ :=
  (3 / 4 : ℝ) * (z.2 0) ^ 2 - (3 / 4 : ℝ) * (z.2 1) ^ 2 + (1 / 4 : ℝ) * (z.2 2) ^ 2 +
    Real.exp (-2 * z.1 1) *
      (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (z.1 2) + h₁ * Real.exp (-(z.1 2))) ^ 2)

theorem oneScalarQ0ZeroHamiltonian_def (h₀ h₁ : ℝ) (z : Config3 × Config3) :
    oneScalarQ0ZeroHamiltonian h₀ h₁ z =
      (3 / 4 : ℝ) * (z.2 0) ^ 2 - (3 / 4 : ℝ) * (z.2 1) ^ 2 + (1 / 4 : ℝ) * (z.2 2) ^ 2 +
        Real.exp (-2 * z.1 1) * (h₀ * h₁ +
          (1 / 2 : ℝ) * (h₀ * Real.exp (z.1 2) + h₁ * Real.exp (-(z.1 2))) ^ 2) := by rfl

private theorem oneScalarQ0ZeroHam_eq (h₀ h₁ : ℝ) (w : Config3 × Config3) :
    oneScalarQ0ZeroHamiltonian h₀ h₁ w = diag3Ham (2 / 3) (-(2 / 3)) 2 (potQ0Zero h₀ h₁) w := by
  rw [oneScalarQ0ZeroHamiltonian_def, diag3Ham, potQ0Zero]; ring

private theorem oneScalarQ0ZeroVelInv_eq (p : Config3) :
    oneScalarQ0ZeroVelInv p = diag3Vel (2 / 3) (-(2 / 3)) 2 p := by
  rw [oneScalarQ0ZeroVelInv_def, diag3Vel]; apply cfg3_ext <;> simp <;> ring

/-- Legendre map of `oneScalarQ0ZeroLagrangian`. -/
theorem linearLegendreMap_oneScalarQ0ZeroLagrangian (h₀ h₁ : ℝ) (q v : Config3) :
    linearLegendreMap (oneScalarQ0ZeroLagrangian h₀ h₁) (q, v) =
      (q, toDual ℝ Config3 (oneScalarQ0ZeroMomentum v)) :=
  linearLegendreMap_diag3Lag (2 / 3) (-(2 / 3)) 2 (potQ0Zero h₀ h₁)
    (fun x ↦ by rw [oneScalarQ0ZeroLagrangian_def, diag3Lag, potQ0Zero]; ring)
    (fun u ↦ by rw [oneScalarQ0ZeroMomentum_def, diag3Mom]) q v

/-- `legendreHamiltonian` of `oneScalarQ0ZeroLagrangian` equals `oneScalarQ0ZeroHamiltonian`. -/
theorem legendreHamiltonian_oneScalarQ0ZeroLagrangian (h₀ h₁ : ℝ) (z : Config3 × Config3) :
    legendreHamiltonian (oneScalarQ0ZeroLagrangian h₀ h₁)
        (fun w ↦ oneScalarQ0ZeroVelInv ((toDual ℝ Config3).symm w.2))
        (z.1, toDual ℝ Config3 z.2) = oneScalarQ0ZeroHamiltonian h₀ h₁ z :=
  legendreHamiltonian_diag3Lag (2 / 3) (-(2 / 3)) 2 (by norm_num) (by norm_num) (by norm_num)
    (potQ0Zero h₀ h₁) (fun x ↦ by rw [oneScalarQ0ZeroLagrangian_def, diag3Lag, potQ0Zero]; ring)
    (oneScalarQ0ZeroHam_eq h₀ h₁) oneScalarQ0ZeroVelInv_eq z

/-- Erratum-corrected conserved current `J₃` for `Q₀ = 0`, carrying the factor `2` in front
of the integral and using `P_{B_hat} = -(2/3) B_hat'`. -/
noncomputable def oneScalarQ0ZeroJ3 (h₀ h₁ : ℝ) (γ : ℝ → Config3 × Config3) (R₀ R : ℝ) : ℝ :=
  (γ R).2 1 - 2 * ∫ s in R₀..R, Real.exp (-2 * (γ s).1 1) *
    (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp ((γ s).1 2) + h₁ * Real.exp (-((γ s).1 2))) ^ 2)

theorem oneScalarQ0ZeroJ3_def (h₀ h₁ : ℝ) (γ : ℝ → Config3 × Config3) (R₀ R : ℝ) :
    oneScalarQ0ZeroJ3 h₀ h₁ γ R₀ R = (γ R).2 1 - 2 * ∫ s in R₀..R, Real.exp (-2 * (γ s).1 1) *
      (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp ((γ s).1 2) +
        h₁ * Real.exp (-((γ s).1 2))) ^ 2) := by rfl

/-- Conservation and Poisson-bracket structure of `(J₁, J₂, J₃)` for `Q₀ = 0`. -/
theorem oneScalarQ0Zero_currents (h₀ h₁ : ℝ) {γ : ℝ → Config3 × Config3} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hγ : ∀ s ∈ U, HasDerivAt γ
      ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
        (oneScalarQ0ZeroHamiltonian h₀ h₁) (γ s)) s)
    {R₀ R : ℝ} (hR₀ : R₀ ∈ U) (hR : R ∈ U) :
    HasDerivAt (fun s ↦ oneScalarQ0ZeroHamiltonian h₀ h₁ (γ s)) 0 R ∧
      HasDerivAt (fun s ↦ (γ s).2 0) 0 R ∧ HasDerivAt (oneScalarQ0ZeroJ3 h₀ h₁ γ R₀) 0 R ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (oneScalarQ0ZeroHamiltonian h₀ h₁) (fun w ↦ w.2 0) (γ R) = 0 ∧
      (stdSymplecticForm (V := Config3)).poissonBracket
        (fun w ↦ w.2 0) (fun w ↦ w.2 1) (γ R) = 0 := by
  have hfc : Continuous (fun q : Config3 ↦ Real.exp (-2 * q 1) *
      (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (q 2) + h₁ * Real.exp (-(q 2))) ^ 2)) :=
    (Real.continuous_exp.comp ((coordProj 1).continuous.const_mul (-2))).mul
      (continuous_const.add (continuous_const.mul
        (((continuous_const.mul (Real.continuous_exp.comp (coordProj 2).continuous)).add
          (continuous_const.mul (Real.continuous_exp.comp
            (coordProj 2).continuous.neg))).pow 2)))
  rw [show oneScalarQ0ZeroJ3 h₀ h₁ γ R₀ = fun s ↦ (γ s).2 1 - 2 * ∫ u in R₀..s,
    Real.exp (-2 * (γ u).1 1) * (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp ((γ u).1 2) +
      h₁ * Real.exp (-((γ u).1 2))) ^ 2) from funext (oneScalarQ0ZeroJ3_def h₀ h₁ γ R₀)]
  exact diag3_cyclic_currents (2 / 3) (-(2 / 3)) 2 (by norm_num) (by norm_num) (by norm_num)
    (potQ0Zero h₀ h₁) (hasFDerivAt_potQ0Zero h₀ h₁) (oneScalarQ0ZeroHamiltonian h₀ h₁)
    oneScalarQ0ZeroVelInv (oneScalarQ0ZeroHam_eq h₀ h₁) oneScalarQ0ZeroVelInv_eq _ hfc γ hU
    hconv hγ 0 1 (fun _ ↦ by simp [gradQ0Zero]) 2 (fun q ↦ by simp [gradQ0Zero]; ring) hR₀ hR

/-- Erratum witness for `Q₀ = 0`: on the global Hamiltonian solution `(h₀, h₁) = (1, -1)`,
`B_hat(R) = log (sqrt 3 * cosh R)`, the corrected `J₃` vanishes identically whereas omitting
the factor `2` yields a non-constant quantity. -/
theorem oneScalarQ0Zero_erratum_witness :
    let γ : ℝ → Config3 × Config3 := fun R ↦
      (mkConfig3 0 (Real.log (Real.sqrt 3 * Real.cosh R)) 0,
       mkConfig3 0 (-(2 / 3 : ℝ) * Real.tanh R) 0)
    (∀ R : ℝ, HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarQ0ZeroHamiltonian 1 (-1)) (γ R)) R) ∧
    (∀ R : ℝ, oneScalarQ0ZeroJ3 1 (-1) γ 0 R = 0) ∧
    ((γ 1).2 1 - ∫ s in (0 : ℝ)..1, Real.exp (-2 * (γ s).1 1) *
      ((1 : ℝ) * (-1) + (1 / 2 : ℝ) * (1 * Real.exp ((γ s).1 2) +
        (-1) * Real.exp (-((γ s).1 2))) ^ 2) ≠ (γ 0).2 1) := by
  intro γ
  have hc_pos R : 0 < Real.sqrt 3 * Real.cosh R :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.cosh_pos R)
  have hexp_B R : Real.exp (-2 * (γ R).1 1) = (3 * (Real.cosh R) ^ 2)⁻¹ := by
    have hlog : -2 * Real.log (Real.sqrt 3 * Real.cosh R) =
        -Real.log ((Real.sqrt 3 * Real.cosh R) ^ 2) := by rw [Real.log_pow]; ring
    simp only [γ, mkConfig3_one, hlog, Real.exp_neg]
    rw [Real.exp_log (sq_pos_of_pos (hc_pos R)), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsol R : HasDerivAt γ ((stdSymplecticForm (V := Config3)).hamiltonianVectorField
      (oneScalarQ0ZeroHamiltonian 1 (-1)) (γ R)) R := by
    rw [stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_diag3Ham (2 / 3) (-(2 / 3)) 2
      (by norm_num) (by norm_num) (by norm_num) (potQ0Zero 1 (-1)) (oneScalarQ0ZeroHam_eq 1 (-1))
      oneScalarQ0ZeroVelInv_eq (hasFDerivAt_potQ0Zero 1 (-1) (γ R).1))]
    have hB : HasDerivAt (fun s ↦ Real.log (Real.sqrt 3 * Real.cosh s)) (Real.tanh R) R := by
      refine (((Real.hasDerivAt_cosh R).const_mul (Real.sqrt 3)).log
        (hc_pos R).ne').congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', (Real.cosh_pos R).ne']
    have hPB : HasDerivAt (fun s ↦ -(2 / 3 : ℝ) * Real.tanh s)
        (-(2 / 3 : ℝ) / (Real.cosh R) ^ 2) R := by
      have hd : HasDerivAt Real.tanh (1 / (Real.cosh R) ^ 2) R := by
        rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s
          from funext Real.tanh_eq_sinh_div_cosh]
        refine ((Real.hasDerivAt_sinh R).div (Real.hasDerivAt_cosh R)
          (Real.cosh_pos R).ne').congr_deriv ?_
        have hch := Real.cosh_sq_sub_sinh_sq R; field_simp [(Real.cosh_pos R).ne']; linarith
      exact (hd.const_mul (-(2 / 3 : ℝ))).congr_deriv (by ring)
    have hq : HasDerivAt (fun s ↦ (γ s).1) (oneScalarQ0ZeroVelInv (γ R).2) R :=
      (hasDerivAt_mkConfig3 (hasDerivAt_const R 0) hB (hasDerivAt_const R 0)).congr_deriv
        (cfg3_ext (by simp [γ, oneScalarQ0ZeroVelInv_def])
          (by simp [γ, oneScalarQ0ZeroVelInv_def]; ring) (by simp [γ, oneScalarQ0ZeroVelInv_def]))
    have hp : HasDerivAt (fun s ↦ (γ s).2) (-(gradQ0Zero 1 (-1) (γ R).1)) R := by
      refine (hasDerivAt_mkConfig3 (hasDerivAt_const R 0) hPB (hasDerivAt_const R 0)).congr_deriv
        (cfg3_ext (by simp [gradQ0Zero]) ?_ (by simp [γ, gradQ0Zero]))
      have heqB := hexp_B R
      simp only [γ, gradQ0Zero, PiLp.neg_apply, mkConfig3_one, mkConfig3_two, neg_zero,
        Real.exp_zero] at heqB ⊢
      rw [heqB]; ring
    exact hq.prodMk hp
  have hcur R := oneScalarQ0Zero_currents 1 (-1) isOpen_univ convex_univ
    (fun s _ ↦ hsol s) (Set.mem_univ 0) (Set.mem_univ R)
  have hzero R : oneScalarQ0ZeroJ3 1 (-1) γ 0 R = 0 := by
    rw [hasDerivAt_const_on_convex convex_univ (fun t _ ↦ (hcur t).2.2.1)
      (Set.mem_univ 0) (Set.mem_univ R), oneScalarQ0ZeroJ3_def, intervalIntegral.integral_same]
    simp [γ, Real.tanh_zero]
  refine ⟨hsol, hzero, fun heq ↦ ?_⟩
  have hJ3_one := hzero 1; rw [oneScalarQ0ZeroJ3_def] at hJ3_one
  have hsinh1 : Real.sinh 1 ≠ 0 := by
    rw [Real.sinh_eq]; have hlt := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1); linarith
  have hgamma0 : (γ 0).2 1 = 0 := by simp [γ, Real.tanh_zero]
  have hgamma1 : (γ 1).2 1 ≠ 0 := by
    simp [γ, Real.tanh_eq_sinh_div_cosh, hsinh1, (Real.cosh_pos 1).ne']
  rw [hgamma0] at heq
  have hint0 : ∫ s in (0 : ℝ)..1, Real.exp (-2 * (γ s).1 1) *
      ((1 : ℝ) * (-1) + (1 / 2 : ℝ) * (1 * Real.exp ((γ s).1 2) +
        (-1) * Real.exp (-((γ s).1 2))) ^ 2) = (γ 1).2 1 := by linarith
  rw [hint0] at hJ3_one; exact hgamma1 (by linarith)

/-- Vanishing Poisson bracket of `J₂ = P_{A_hat}` with the integrand of `J₃` in the
`Q₀ = 0` limit, confirming `{J₂, J₃} = 0` including the integral term. -/
theorem poissonBracket_oneScalarQ0Zero_J2_integrand (h₀ h₁ : ℝ) (z : Config3 × Config3) :
    (stdSymplecticForm (V := Config3)).poissonBracket (fun w ↦ w.2 0)
        (fun w ↦ Real.exp (-2 * w.1 1) *
          (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (w.1 2) + h₁ * Real.exp (-(w.1 2))) ^ 2))
        z = 0 :=
  poissonBracket_momCoord_const_dir 0 _ z fun t ↦ by simp [basis3]

/-- Linear independence of the differentials `(dH_{Q₀=0}, dJ₂, d(P_{B_hat} + Φ(B_hat, φ)))`
whenever `P_φ ≠ 0`. -/
theorem linearIndependent_oneScalarQ0Zero_currents (h₀ h₁ : ℝ) (Φ : ℝ × ℝ → ℝ)
    {z : Config3 × Config3} (hΦ : DifferentiableAt ℝ Φ (z.1 1, z.1 2)) (hz₂ : z.2 2 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (oneScalarQ0ZeroHamiltonian h₀ h₁) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 0) z,
        fderiv ℝ (fun w : Config3 × Config3 ↦ w.2 1 + Φ (w.1 1, w.1 2)) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hd1 := (hasFDerivAt_diag3Ham (2 / 3) (-(2 / 3)) 2 (by norm_num) (by norm_num) (by norm_num)
    (potQ0Zero h₀ h₁) (oneScalarQ0ZeroHam_eq h₀ h₁) oneScalarQ0ZeroVelInv_eq
    (hasFDerivAt_potQ0Zero h₀ h₁ z.1)).fderiv
  have hd2 := (hfd_snd_proj 0 z).fderiv
  have hPhi : HasFDerivAt (fun w : Config3 × Config3 ↦ w.2 1 + Φ (w.1 1, w.1 2))
      (((innerSL ℝ (0 : Config3)).coprod (innerSL ℝ (basis3 1))) +
        (fderiv ℝ Φ (z.1 1, z.1 2)).comp
          (((coordProj 1).comp (.fst ℝ Config3 Config3)).prod
            ((coordProj 2).comp (.fst ℝ Config3 Config3)))) z :=
    (hfd_snd_proj 1 z).add (hΦ.hasFDerivAt.comp z ((hfd_fst 1 z).prodMk (hfd_fst 2 z)))
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have eval_mom (v : Config3) :
      c 0 * ((3 / 2 : ℝ) * z.2 0 * v 0 + (-(3 / 2 : ℝ) * z.2 1) * v 1 + (z.2 2 / 2) * v 2) +
        c 1 * v 0 + c 2 * v 1 = 0 := by
    have h0 := DFunLike.congr_fun hc ((0 : Config3), v)
    rw [hd1, hd2, hPhi.fderiv] at h0
    simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, innerSL_apply_apply, inner_zero_left, inner_eq_sum, oneScalarQ0ZeroVelInv_def,
      basis3, mkConfig3_zero, mkConfig3_one, mkConfig3_two, PiLp.zero_apply, coordProj_apply,
      mul_zero, add_zero, zero_add] at h0
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h0
    linarith
  have hc0 : c 0 = 0 := by
    have h0' := eval_mom (mkConfig3 0 0 1)
    simp only [mkConfig3_zero, mkConfig3_one, mkConfig3_two, mul_zero, mul_one, zero_add,
      add_zero] at h0'
    exact (mul_eq_zero.mp h0').resolve_right (div_ne_zero hz₂ two_ne_zero)
  have hc1 : c 1 = 0 := by
    have h1' := eval_mom (mkConfig3 1 0 0)
    simp only [hc0, zero_mul, zero_add, mkConfig3_zero, mkConfig3_one, mkConfig3_two, mul_one,
      mul_zero, add_zero] at h1'
    exact h1'
  have hc2 : c 2 = 0 := by
    have h2' := eval_mom (mkConfig3 0 1 0)
    simp only [hc0, hc1, zero_mul, zero_add, mkConfig3_zero, mkConfig3_one, mkConfig3_two, mul_one,
      mul_zero, add_zero] at h2'
    exact h2'
  fin_cases i <;> assumption

end LimitingQ0Zero

end Papers.arxiv_2404_18247
