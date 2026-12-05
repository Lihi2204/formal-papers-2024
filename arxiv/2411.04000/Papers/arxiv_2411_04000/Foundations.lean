module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.BanachHolomorphic.Analyticity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Operator-Valued Holomorphic Functions, Shifted Disks, and Extremal Möbius Maps

Foundational definitions and results under standard Lean axioms for Banach- and operator-valued
bounded holomorphic functions `H^∞(Ω, B(H))` on simply connected planar domains `Ω ⊆ ℂ`:

1. Maclaurin coefficients `maclaurinCoeffAt` and `maclaurinCoeff`, Taylor expansion, Cauchy
   coefficient estimates, and radial summability on the open unit disk.
2. Bounded holomorphic function classes `IsBoundedHolomorphicOn`, `supNormOn`, and
   `IsUnitBallHolomorphicOn`, with unimodular scalar-initial rigidity and the Banach Schwarz–Pick
   origin bound.
3. Shifted disks `shiftedDisk`, operator Bohr majorants `opBohrMajorant`, and normalized subdisk
   area functionals `opSubdiskArea` (including symmetry `opSubdiskArea_neg`).
4. Extremal scalar-times-identity Möbius operators `diskMoebiusOp`, `diskMoebiusSubOp`, and
   `shiftedMoebiusOp`, together with their Maclaurin expansions and Bohr majorant series.

Operator Anderson–Rovnyak coefficient bounds, the domain constant `lambdaH`, and background
theorems on the unit disk and shifted disks are developed in
`Papers.arxiv_2411_04000.OperatorCoefficientBounds`.

## Main declarations

* `Papers.arxiv_2411_04000.maclaurinCoeffAt`, `Papers.arxiv_2411_04000.maclaurinCoeff`,
  `Papers.arxiv_2411_04000.norm_maclaurinCoeff_le_cauchy`.
* `Papers.arxiv_2411_04000.IsBoundedHolomorphicOn`, `Papers.arxiv_2411_04000.supNormOn`,
  `Papers.arxiv_2411_04000.IsUnitBallHolomorphicOn`,
  `Papers.arxiv_2411_04000.eqOn_const_of_maclaurinCoeff_zero_eq_smul_one`,
  `Papers.arxiv_2411_04000.norm_apply_le_schwarzPick_ball`.
* `Papers.arxiv_2411_04000.shiftedDisk`, `Papers.arxiv_2411_04000.opBohrMajorant`,
  `Papers.arxiv_2411_04000.opSubdiskArea`, `Papers.arxiv_2411_04000.opSubdiskArea_neg`.
* `Papers.arxiv_2411_04000.diskMoebiusOp`, `Papers.arxiv_2411_04000.diskMoebiusSubOp`,
  `Papers.arxiv_2411_04000.shiftedMoebiusOp`,
  `Papers.arxiv_2411_04000.opBohrMajorant_shiftedMoebiusOp`.

## Source correspondence

Corresponds to the preliminary function spaces, Maclaurin expansions, subdisk area functional,
shifted disks `Ω_γ`, and extremal Möbius families in Sections 1–3 of Ahammed and Ahamed
(`arXiv:2411.04000v1`).
-/

@[expose] public section

namespace Papers.arxiv_2411_04000

open Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Maclaurin Coefficients and Radial Summability -/

section MaclaurinCoeff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The `n`-th Taylor coefficient `(n!)⁻¹ • iteratedDeriv n f a` of `f : ℂ → E` at `a`. -/
noncomputable def maclaurinCoeffAt (f : ℂ → E) (a : ℂ) (n : ℕ) : E :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f a

theorem maclaurinCoeffAt_def (f : ℂ → E) (a : ℂ) (n : ℕ) :
    maclaurinCoeffAt f a n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n f a := rfl

@[simp, grind =]
theorem maclaurinCoeffAt_zero (f : ℂ → E) (a : ℂ) : maclaurinCoeffAt f a 0 = f a := by
  simp [maclaurinCoeffAt]

@[simp, grind =]
theorem maclaurinCoeffAt_one (f : ℂ → E) (a : ℂ) : maclaurinCoeffAt f a 1 = deriv f a := by
  simp [maclaurinCoeffAt]

/-- Local congruence of Taylor coefficients at `a` under eventual equality near `a`. -/
theorem maclaurinCoeffAt_congr_nhds {f₁ f₂ : ℂ → E} {a : ℂ} (h : f₁ =ᶠ[𝓝 a] f₂) (n : ℕ) :
    maclaurinCoeffAt f₁ a n = maclaurinCoeffAt f₂ a n := by
  rw [maclaurinCoeffAt_def, maclaurinCoeffAt_def, h.iteratedDeriv_eq n]

/-- Congruence of Taylor coefficients at `a ∈ s` for functions agreeing on an open set `s`. -/
theorem maclaurinCoeffAt_congr {f₁ f₂ : ℂ → E} {s : Set ℂ} (hs : IsOpen s) {a : ℂ} (ha : a ∈ s)
    (h : EqOn f₁ f₂ s) (n : ℕ) : maclaurinCoeffAt f₁ a n = maclaurinCoeffAt f₂ a n :=
  maclaurinCoeffAt_congr_nhds (eventuallyEq_of_mem (hs.mem_nhds ha) h) n

/-- The `n`-th Maclaurin coefficient `(n!)⁻¹ • iteratedDeriv n f 0` of `f : ℂ → E` at `0`. -/
noncomputable def maclaurinCoeff (f : ℂ → E) (n : ℕ) : E := maclaurinCoeffAt f 0 n

theorem maclaurinCoeff_def (f : ℂ → E) (n : ℕ) :
    maclaurinCoeff f n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0 := rfl

@[simp, grind =]
theorem maclaurinCoeff_zero (f : ℂ → E) : maclaurinCoeff f 0 = f 0 := maclaurinCoeffAt_zero f 0

@[simp, grind =]
theorem maclaurinCoeff_one (f : ℂ → E) : maclaurinCoeff f 1 = deriv f 0 := maclaurinCoeffAt_one f 0

@[simp]
theorem maclaurinCoeff_const (c : E) (n : ℕ) :
    maclaurinCoeff (fun _ ↦ c) n = if n = 0 then c else 0 := by
  rw [maclaurinCoeff_def, iteratedDeriv_const]; split_ifs with hn <;> simp [hn]

/-- Local congruence of Maclaurin coefficients under eventual equality near `0`. -/
theorem maclaurinCoeff_congr_nhds {f₁ f₂ : ℂ → E} (h : f₁ =ᶠ[𝓝 0] f₂) (n : ℕ) :
    maclaurinCoeff f₁ n = maclaurinCoeff f₂ n := maclaurinCoeffAt_congr_nhds h n

/-- Congruence of Maclaurin coefficients for functions agreeing on the open unit disk. -/
theorem maclaurinCoeff_congr {f₁ f₂ : ℂ → E} (h : EqOn f₁ f₂ (ball 0 1)) (n : ℕ) :
    maclaurinCoeff f₁ n = maclaurinCoeff f₂ n :=
  maclaurinCoeffAt_congr isOpen_ball (mem_ball_self zero_lt_one) h n

/-- Compatibility between `maclaurinCoeff` on scalar maps and `Complex.taylorCoeffZero`. -/
theorem maclaurinCoeff_eq_taylorCoeffZero (f : ℂ → ℂ) (n : ℕ) :
    maclaurinCoeff f n = Complex.taylorCoeffZero f n := by
  rw [maclaurinCoeff_def, Complex.taylorCoeffZero_def, smul_eq_mul, div_eq_inv_mul]

private lemma clm_iteratedDeriv_comp [CompleteSpace E] (L : E →L[ℂ] F) {f : ℂ → E} {s : Set ℂ}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (n : ℕ) :
    ∀ x ∈ s, iteratedDeriv n (L ∘ f) x = L (iteratedDeriv n f x) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hev : iteratedDeriv n (L ∘ f) =ᶠ[𝓝 x] L ∘ iteratedDeriv n f :=
      eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ ih y hy
    have hcd : ContDiffOn ℂ ⊤ f s := hf.contDiffOn_of_completeSpace hs
    have hdiff_n : DifferentiableAt ℂ (iteratedDeriv n f) x := by
      have hdw := hcd.differentiableOn_iteratedDerivWithin (m := n) (by simp) hs.uniqueDiffOn x hx
      have hev_eq : iteratedDerivWithin n f s =ᶠ[𝓝 x] iteratedDeriv n f :=
        eventually_of_mem (hs.mem_nhds hx) fun y hy ↦
          iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn
            (((hcd y hy).contDiffAt (hs.mem_nhds hy)).of_le (by simp)) hy
      exact (hdw.differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq hev_eq.symm
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    exact (L.hasFDerivAt.comp_hasDerivAt x hdiff_n.hasDerivAt).deriv

/-- Continuous linear maps commute with `maclaurinCoeffAt` on open domains of holomorphy. -/
theorem map_maclaurinCoeffAt [CompleteSpace E] (L : E →L[ℂ] F) {f : ℂ → E} {s : Set ℂ}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {a : ℂ} (ha : a ∈ s) (n : ℕ) :
    L (maclaurinCoeffAt f a n) = maclaurinCoeffAt (L ∘ f) a n := by
  rw [maclaurinCoeffAt_def, maclaurinCoeffAt_def, map_smul, clm_iteratedDeriv_comp L hs hf n a ha]

/-- Continuous linear maps commute with `maclaurinCoeff` for functions holomorphic on `B(0, 1)`. -/
theorem map_maclaurinCoeff [CompleteSpace E] (L : E →L[ℂ] F) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    L (maclaurinCoeff f n) = maclaurinCoeff (L ∘ f) n :=
  map_maclaurinCoeffAt L isOpen_ball hf (mem_ball_self zero_lt_one) n

/-- Maclaurin coefficient of a scalar holomorphic function tensored with a constant vector `v`. -/
theorem maclaurinCoeff_smul_const {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (v : E) (n : ℕ) : maclaurinCoeff (fun z ↦ g z • v) n = maclaurinCoeff g n • v := by
  have hcd := ((hg.contDiffOn_of_completeSpace isOpen_ball).contDiffAt
    (ball_mem_nhds 0 one_pos)).of_le (le_top : (n : WithTop ℕ∞) ≤ ⊤)
  rw [maclaurinCoeff_def, maclaurinCoeff_def, iteratedDeriv_smul_const hcd v, smul_assoc]

/-- Power-series expansion `f z = ∑' n, z ^ n • maclaurinCoeff f n` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_maclaurinCoeff [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball 0 1) : HasSum (fun n : ℕ ↦ z ^ n • maclaurinCoeff f n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ by
    rw [sub_zero, maclaurinCoeff_def, smul_comm]

/-- Uniqueness of Maclaurin coefficients from a convergent power series in a neighborhood of `0`. -/
theorem maclaurinCoeff_eq_of_hasSum_nhds [CompleteSpace E] {f : ℂ → E} {c : ℕ → E}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ z ^ n • c n) (f z)) (n : ℕ) :
    maclaurinCoeff f n = c n := by
  let q : FormalMultilinearSeries ℂ ℂ E := fun k ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (c k)
  obtain ⟨r, hr⟩ : HasFPowerSeriesAt f q 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun z hz ↦ by
    rw [zero_add]
    exact hz.congr_fun fun k ↦ by
      simp [q, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply]
  have hfac := hr.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [maclaurinCoeff_def, ← hfac, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfn,
    one_smul]
  simp [q]

/-- Uniqueness of Maclaurin coefficients from a power series converging on `B(0, 1)`. -/
theorem maclaurinCoeff_eq_of_hasSum_ball [CompleteSpace E] {f : ℂ → E} {c : ℕ → E}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • c n) (f z)) (n : ℕ) :
    maclaurinCoeff f n = c n :=
  maclaurinCoeff_eq_of_hasSum_nhds (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) h) n

/-- Scaling formula `maclaurinCoeff (fun z ↦ f (u * z)) n = u ^ n • maclaurinCoeff f n` (`‖u‖ ≤ 1`).
-/
theorem maclaurinCoeff_comp_mul [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    maclaurinCoeff (fun z ↦ f (u * z)) n = u ^ n • maclaurinCoeff f n := by
  refine maclaurinCoeff_eq_of_hasSum_ball (f := fun z ↦ f (u * z))
    (c := fun k ↦ u ^ k • maclaurinCoeff f k) (fun z hz ↦ ?_) n
  have huz : u * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt (mem_ball_zero_iff.mp hz)
  exact (hasSum_maclaurinCoeff hf huz).congr_fun fun k ↦ by
    rw [mul_pow, smul_smul, mul_comm (u ^ k) (z ^ k), ← smul_smul]

/-- Index-shift formula for the Maclaurin coefficients of `z ↦ z ^ m • f z`. -/
theorem maclaurinCoeff_pow_smul [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (m n : ℕ) :
    maclaurinCoeff (fun z ↦ z ^ m • f z) n = if m ≤ n then maclaurinCoeff f (n - m) else 0 := by
  have hcd : ContDiffAt ℂ n f 0 :=
    ((hf.contDiffOn_of_completeSpace isOpen_ball).contDiffAt
      (ball_mem_nhds 0 one_pos)).of_le (le_top : (n : WithTop ℕ∞) ≤ ⊤)
  rw [maclaurinCoeff_def]
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hcd_d : ContDiffAt ℂ (m + d) f 0 :=
      ((hf.contDiffOn_of_completeSpace isOpen_ball).contDiffAt
        (ball_mem_nhds 0 one_pos)).of_le (le_top : ((m + d : ℕ) : WithTop ℕ∞) ≤ ⊤)
    have hleib := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul m d hcd_d
    rw [show d + m = m + d by omega]
    simpa [maclaurinCoeff_def, add_sub_cancel_right] using hleib
  · simp only [hmn, ↓reduceIte]
    have hlt : n < m := Nat.lt_of_not_le hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show (fun z : ℂ ↦ z ^ (n + k + 1) • f z) =
        fun z : ℂ ↦ (z - 0) ^ n • ((z - 0) ^ (k + 1) • f z) from funext fun z ↦ by
          rw [sub_zero, smul_smul, ← pow_add, add_assoc]]
    have hcd' : ContDiffAt ℂ n (fun z : ℂ ↦ (z - 0) ^ (k + 1) • f z) 0 :=
      ((by fun_prop : ContDiffAt ℂ n (fun z : ℂ ↦ (z - 0) ^ (k + 1)) 0)).smul hcd
    rw [TauCeti.iteratedDeriv_pow_sub_smul_self hcd', sub_self, zero_pow (Nat.succ_ne_zero k),
      zero_smul, smul_zero, smul_zero]

/-- **Cauchy coefficient estimate** on `Metric.ball (0 : ℂ) R`. -/
theorem norm_maclaurinCoeff_le_cauchy [CompleteSpace E] {f : ℂ → E} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hbd : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) (n : ℕ) : ‖maclaurinCoeff f n‖ ≤ M / R ^ n := by
  have hmem : ∀ w ∈ ball (0 : ℂ) 1, (R : ℂ) * w ∈ ball (0 : ℂ) R := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hR
  have hrescale : maclaurinCoeff (fun w ↦ f ((R : ℂ) * w)) n =
      (R : ℂ) ^ n • maclaurinCoeff f n :=
    maclaurinCoeff_eq_of_hasSum_ball (f := fun w ↦ f ((R : ℂ) * w))
      (c := fun k ↦ (R : ℂ) ^ k • maclaurinCoeff f k) (fun w hw ↦
        (Complex.hasSum_taylorSeries_on_ball hf (hmem w hw)).congr_fun fun k ↦ by
          rw [sub_zero, maclaurinCoeff_def, mul_pow, smul_comm (w ^ k), smul_smul, smul_smul,
            smul_smul]
          congr 1; ring) n
  have hfR_diff : DifferentiableOn ℂ (fun w ↦ f ((R : ℂ) * w)) (ball 0 1) := fun w hw ↦
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hmem w hw))).comp w
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hcoeff0 : maclaurinCoeff (fun w ↦ f ((R : ℂ) * w)) n = 0 :=
      (maclaurinCoeff_congr (fun w hw ↦ norm_le_zero_iff.mp (hbd _ (hmem w hw))) n).trans
        (by simp)
    rw [hcoeff0] at hrescale
    have hmc : maclaurinCoeff f n = 0 := by
      simpa [smul_smul, inv_mul_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hR.ne'))] using
        (congrArg (fun v : E ↦ ((R : ℂ) ^ n)⁻¹ • v) hrescale).symm
    simp [hmc]
  · by_cases hzero : maclaurinCoeff f n = 0
    · rw [hzero, norm_zero]; exact div_nonneg hM_pos.le (pow_nonneg hR.le n)
    obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector ℂ (maclaurinCoeff f n)
      (norm_ne_zero_iff.mpr hzero)
    let g : ℂ → ℂ := fun w ↦ (M : ℂ)⁻¹ * ℓ (f ((R : ℂ) * w))
    have hg_schur : Complex.IsDiskSchur g := Complex.isDiskSchur_iff.mpr
      ⟨(ℓ.differentiable.comp_differentiableOn hfR_diff).const_mul _, fun w hw ↦ by
        rw [norm_mul, norm_inv, Complex.norm_of_nonneg hM_pos.le, inv_mul_le_one₀ hM_pos]
        calc ‖ℓ (f ((R : ℂ) * w))‖ ≤ ‖ℓ‖ * ‖f ((R : ℂ) * w)‖ := ℓ.le_opNorm _
          _ = ‖f ((R : ℂ) * w)‖ := by rw [hℓ_norm, one_mul]
          _ ≤ M := hbd _ (hmem w hw)⟩
    have hcoeff_g : Complex.taylorCoeffZero g n =
        (M : ℂ)⁻¹ * ((R : ℂ) ^ n * ℓ (maclaurinCoeff f n)) := by
      have hL : g = ((M : ℂ)⁻¹ • ℓ) ∘ (fun w ↦ f ((R : ℂ) * w)) := by ext w; simp [g]
      rw [← maclaurinCoeff_eq_taylorCoeffZero, hL, ← map_maclaurinCoeff _ hfR_diff n, hrescale]
      simp [smul_eq_mul]; ring
    have hbd_g : ‖Complex.taylorCoeffZero g n‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hg_schur.norm_le_one (mem_ball_self one_pos)
      · exact (hg_schur.norm_taylorCoeffZero_le hn).trans (by nlinarith [norm_nonneg (g 0)])
    rw [hcoeff_g, norm_mul, norm_inv, Complex.norm_of_nonneg hM_pos.le, norm_mul, norm_pow,
      Complex.norm_of_nonneg hR.le, hℓ_eq, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), inv_mul_le_one₀ hM_pos, mul_comm (R ^ n)] at hbd_g
    exact (le_div_iff₀ (pow_pos hR n)).mpr hbd_g

/-- Radial summability of `‖maclaurinCoeff f n‖ * r ^ n` on `[0, 1)`. -/
theorem summable_norm_maclaurinCoeff_mul_pow [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖maclaurinCoeff f n‖ * r ^ n := by
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn
    ⟨0, mem_closedBall_self hρ0.le⟩ (hf.continuousOn.mono (closedBall_subset_ball hρ1)).norm
  have hcauchy := norm_maclaurinCoeff_le_cauchy hρ0 (norm_nonneg (f z₀))
    (hf.mono (ball_subset_ball hρ1.le)) fun z hz ↦ hz₀_max (ball_subset_closedBall hz)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le)
      ((div_lt_one hρ0).mpr (by dsimp [ρ]; linarith))).mul_left ‖f z₀‖)
  calc ‖maclaurinCoeff f n‖ * r ^ n ≤ (‖f z₀‖ / ρ ^ n) * r ^ n :=
        mul_le_mul_of_nonneg_right (hcauchy n) (pow_nonneg hr0 n)
    _ = ‖f z₀‖ * (r / ρ) ^ n := by
        rw [div_pow r ρ n, div_mul_eq_mul_div, mul_div_assoc]

/-- Radial summability of `‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n)` on `[0, 1)`. -/
theorem summable_norm_maclaurinCoeff_sq_mul_pow [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n) := by
  have hs := summable_norm_maclaurinCoeff_mul_pow hf hr0 hr1
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hs.mul_left (∑' k : ℕ, ‖maclaurinCoeff f k‖ * r ^ k))
  rw [show ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n) = (‖maclaurinCoeff f n‖ * r ^ n) ^ 2 by
    rw [mul_pow, ← pow_mul, mul_comm n 2]]
  simpa [sq] using mul_le_mul_of_nonneg_right (hs.le_tsum n fun k _ ↦ by positivity)
    (by positivity)

/-- Radial summability of `n * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n)` on `[0, 1)`. -/
theorem summable_mul_norm_maclaurinCoeff_sq_mul_pow [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hs := summable_norm_maclaurinCoeff_sq_mul_pow hf hρ0.le hρ1
  set C : ℝ := ∑' k : ℕ, ‖maclaurinCoeff f k‖ ^ 2 * ρ ^ (2 * k)
  have hq1 : ‖(r / ρ) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ (div_nonneg hr0 hρ0.le) ((div_lt_one hρ0).mpr (by dsimp [ρ]; linarith))
      two_ne_zero
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left C)
  have hle : ‖maclaurinCoeff f n‖ ^ 2 * ρ ^ (2 * n) ≤ C := hs.le_tsum n fun k _ ↦ by positivity
  have hρ2n : ρ ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hρ0.ne'
  have hid : (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n) =
      (‖maclaurinCoeff f n‖ ^ 2 * ρ ^ (2 * n)) * ((n : ℝ) ^ 1 * ((r / ρ) ^ 2) ^ n) := by
    have hpow : ((r / ρ) ^ 2) ^ n = r ^ (2 * n) / ρ ^ (2 * n) := by
      rw [← pow_mul (r / ρ) 2 n, div_pow r ρ (2 * n)]
    rw [pow_one, hpow]
    calc (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n)
        = (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 *
            (ρ ^ (2 * n) * (r ^ (2 * n) / ρ ^ (2 * n))) := by rw [mul_div_cancel₀ _ hρ2n]
      _ = (‖maclaurinCoeff f n‖ ^ 2 * ρ ^ (2 * n)) *
            ((n : ℝ) * (r ^ (2 * n) / ρ ^ (2 * n))) := by ac_rfl
  rw [hid]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end MaclaurinCoeff

/-! ### Section 2: Bounded Holomorphic Classes, Rigidity, and Schwarz–Pick Origin Bound -/

section BoundedHolomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `IsBoundedHolomorphicOn Ω f`: `f : ℂ → E` is holomorphic and uniformly norm-bounded on `Ω`. -/
def IsBoundedHolomorphicOn (Ω : Set ℂ) (f : ℂ → E) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ ≤ C

theorem isBoundedHolomorphicOn_def (Ω : Set ℂ) (f : ℂ → E) :
    IsBoundedHolomorphicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ ≤ C := Iff.rfl

@[simp, grind =]
theorem isBoundedHolomorphicOn_iff {Ω : Set ℂ} {f : ℂ → E} :
    IsBoundedHolomorphicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ ≤ C := Iff.rfl

/-- The `H^∞(Ω, E)` supremum norm `sup_{z ∈ Ω} ‖f z‖`. -/
noncomputable def supNormOn (Ω : Set ℂ) (f : ℂ → E) : ℝ := sSup ((fun z ↦ ‖f z‖) '' Ω)

omit [NormedSpace ℂ E] in
theorem supNormOn_def (Ω : Set ℂ) (f : ℂ → E) :
    supNormOn Ω f = sSup ((fun z ↦ ‖f z‖) '' Ω) := rfl

omit [NormedSpace ℂ E] in
/-- Non-negativity of the `H^∞` supremum norm `supNormOn Ω f`. -/
theorem supNormOn_nonneg (Ω : Set ℂ) (f : ℂ → E) : 0 ≤ supNormOn Ω f :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- Holomorphy on `Ω` extracted from `IsBoundedHolomorphicOn Ω f`. -/
theorem IsBoundedHolomorphicOn.differentiableOn {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsBoundedHolomorphicOn Ω f) : DifferentiableOn ℂ f Ω := hf.1

/-- Boundedness above of `{‖f z‖ | z ∈ Ω}` for `f` bounded holomorphic on `Ω`. -/
theorem IsBoundedHolomorphicOn.bddAbove_norm {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsBoundedHolomorphicOn Ω f) : BddAbove ((fun z ↦ ‖f z‖) '' Ω) := by
  obtain ⟨C, hC⟩ := hf.2; exact ⟨C, fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hC z hz⟩

/-- Pointwise bound `‖f z‖ ≤ supNormOn Ω f` for `z ∈ Ω`. -/
theorem IsBoundedHolomorphicOn.norm_apply_le_supNormOn {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsBoundedHolomorphicOn Ω f) {z : ℂ} (hz : z ∈ Ω) : ‖f z‖ ≤ supNormOn Ω f :=
  le_csSup hf.bddAbove_norm ⟨z, hz, rfl⟩

omit [NormedSpace ℂ E] in
/-- Upper bound on `supNormOn Ω f` from a non-negative pointwise bound on `Ω`. -/
theorem supNormOn_le_of_forall_le {Ω : Set ℂ} {f : ℂ → E} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z ∈ Ω, ‖f z‖ ≤ M) : supNormOn Ω f ≤ M :=
  Real.sSup_le (fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hbd z hz) hM

/-- `IsUnitBallHolomorphicOn Ω f`: `f : ℂ → E` is holomorphic on `Ω` with `‖f z‖ ≤ 1`. -/
def IsUnitBallHolomorphicOn (Ω : Set ℂ) (f : ℂ → E) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1

theorem isUnitBallHolomorphicOn_def (Ω : Set ℂ) (f : ℂ → E) :
    IsUnitBallHolomorphicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isUnitBallHolomorphicOn_iff {Ω : Set ℂ} {f : ℂ → E} :
    IsUnitBallHolomorphicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1 := Iff.rfl

/-- Holomorphy on `Ω` extracted from `IsUnitBallHolomorphicOn Ω f`. -/
theorem IsUnitBallHolomorphicOn.differentiableOn {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) : DifferentiableOn ℂ f Ω := hf.1

/-- Pointwise norm bound `‖f z‖ ≤ 1` for `z ∈ Ω`. -/
theorem IsUnitBallHolomorphicOn.norm_le_one {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) {z : ℂ} (hz : z ∈ Ω) : ‖f z‖ ≤ 1 := hf.2 z hz

/-- Every unit-ball holomorphic map on `Ω` belongs to `IsBoundedHolomorphicOn Ω`. -/
theorem IsUnitBallHolomorphicOn.isBoundedHolomorphicOn {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) : IsBoundedHolomorphicOn Ω f := ⟨hf.1, 1, hf.2⟩

/-- Bound `supNormOn Ω f ≤ 1` for unit-ball holomorphic maps on `Ω`. -/
theorem IsUnitBallHolomorphicOn.supNormOn_le_one {Ω : Set ℂ} {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) : supNormOn Ω f ≤ 1 :=
  supNormOn_le_of_forall_le zero_le_one hf.2

/-- Equivalence between `IsUnitBallHolomorphicOn Ω f` and `H^∞` norm at most `1`. -/
theorem isUnitBallHolomorphicOn_iff_isBoundedHolomorphicOn_and_supNormOn_le_one
    {Ω : Set ℂ} {f : ℂ → E} :
    IsUnitBallHolomorphicOn Ω f ↔ IsBoundedHolomorphicOn Ω f ∧ supNormOn Ω f ≤ 1 :=
  ⟨fun hf ↦ ⟨hf.isBoundedHolomorphicOn, hf.supNormOn_le_one⟩,
   fun ⟨hbd, hsup⟩ ↦ ⟨hbd.differentiableOn, fun _ hz ↦
     (hbd.norm_apply_le_supNormOn hz).trans hsup⟩⟩

/-- Restriction of `IsUnitBallHolomorphicOn` to a subdomain `Ω₁ ⊆ Ω₂`. -/
theorem IsUnitBallHolomorphicOn.mono {Ω₁ Ω₂ : Set ℂ} {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω₂ f) (hsub : Ω₁ ⊆ Ω₂) : IsUnitBallHolomorphicOn Ω₁ f :=
  ⟨hf.1.mono hsub, fun z hz ↦ hf.2 z (hsub hz)⟩

/-- Congruence of `IsUnitBallHolomorphicOn` under pointwise equality on `Ω`. -/
theorem IsUnitBallHolomorphicOn.congr {Ω : Set ℂ} {f₁ f₂ : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f₁) (h : EqOn f₁ f₂ Ω) : IsUnitBallHolomorphicOn Ω f₂ :=
  ⟨hf.1.congr h.symm, fun z hz ↦ by rw [← h hz]; exact hf.2 z hz⟩

/-- Precomposition of `IsUnitBallHolomorphicOn` with a holomorphic map `φ : Ω₁ → Ω₂`. -/
theorem IsUnitBallHolomorphicOn.comp_mapsTo {Ω₁ Ω₂ : Set ℂ} {f : ℂ → E} {φ : ℂ → ℂ}
    (hf : IsUnitBallHolomorphicOn Ω₂ f) (hφ_diff : DifferentiableOn ℂ φ Ω₁)
    (hφ_maps : MapsTo φ Ω₁ Ω₂) : IsUnitBallHolomorphicOn Ω₁ (f ∘ φ) :=
  ⟨hf.1.comp hφ_diff hφ_maps, fun z hz ↦ hf.2 (φ z) (hφ_maps hz)⟩

/-- Constant scalar multiples `c • 1` with `‖c‖ ≤ 1` are unit-ball holomorphic on any `Ω`. -/
theorem isUnitBallHolomorphicOn_const_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω : Set ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsUnitBallHolomorphicOn Ω (fun _ : ℂ ↦ c • (1 : H →L[ℂ] H)) :=
  ⟨differentiableOn_const _, fun _ _ ↦ by
    rw [norm_smul]
    exact (mul_le_mul hc ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)⟩

/-- Bound `‖maclaurinCoeff f n‖ ≤ 1` for unit-ball holomorphic functions on `Ω ⊇ B(0, 1)`. -/
theorem IsUnitBallHolomorphicOn.norm_maclaurinCoeff_le_one [CompleteSpace E]
    {Ω : Set ℂ} (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) (n : ℕ) : ‖maclaurinCoeff f n‖ ≤ 1 := by
  have hf1 := hf.mono hball
  simpa using norm_maclaurinCoeff_le_cauchy zero_lt_one zero_le_one hf1.1 hf1.2 n

/-- **Unimodular scalar-initial rigidity on `B(0, 1)`**: if `‖f z‖ ≤ 1` on `B(0, 1)` and
`f 0 = c • 1` with `‖c‖ = 1`, then `f` is identically `c • 1` on `B(0, 1)`. -/
theorem eqOn_const_of_maclaurinCoeff_zero_eq_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (ball 0 1) f)
    {c : ℂ} (hc : ‖c‖ = 1) (hf0 : f 0 = c • (1 : H →L[ℂ] H)) :
    EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) (ball 0 1) := by
  intro z hz; ext x
  have hL : DifferentiableOn ℂ (fun w : ℂ ↦ ⟪c • x, f w x⟫_ℂ) (ball 0 1) :=
    (innerSL ℂ (c • x)).differentiable.comp_differentiableOn
      ((ContinuousLinearMap.apply ℂ H x).differentiable.comp_differentiableOn hf.1)
  have hcx : ‖c • x‖ = ‖x‖ := by rw [norm_smul, hc, one_mul]
  have hmax : IsMaxOn (norm ∘ (fun w : ℂ ↦ ⟪c • x, f w x⟫_ℂ)) (ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    change ‖⟪c • x, f w x⟫_ℂ‖ ≤ ‖⟪c • x, f 0 x⟫_ℂ‖
    have hlhs : ‖⟪c • x, f w x⟫_ℂ‖ ≤ ‖x‖ ^ 2 := (norm_inner_le_norm _ _).trans <| by
      rw [hcx, sq]; exact mul_le_mul_of_nonneg_left
        ((f w).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x) (hf.2 w hw)))
        (norm_nonneg x)
    have hrhs : ‖⟪c • x, f 0 x⟫_ℂ‖ = ‖x‖ ^ 2 := by
      rw [hf0, smul_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hcx]
      simp [Complex.norm_real]
    linarith
  have hinner_eq : ⟪c • x, f z x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    have := (Complex.eq_const_of_exists_max hL (mem_ball_self zero_lt_one) hmax) hz
    rw [hf0, smul_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hcx] at this
    simpa using this
  have hfz_norm : ‖f z x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((f z).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x) (hf.2 z hz))) 2
  have hre : RCLike.re ⟪f z x, c • x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [← inner_conj_symm, hinner_eq, Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  have hcx_sq : ‖c • x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hcx]
  have hdiff_sq : ‖f z x - c • x‖ ^ 2 ≤ 0 := by rw [norm_sub_sq (𝕜 := ℂ), hcx_sq, hre]; linarith
  have hzero : f z x - c • x = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (f z x - c • x)])
  simpa using sub_eq_zero.mp hzero

/-- **Unimodular scalar-initial rigidity on connected domains `Ω ⊇ B(0, 1)`**. -/
theorem eqOn_const_of_maclaurinCoeff_zero_eq_smul_one_of_isConnected {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f) {c : ℂ} (hc : ‖c‖ = 1)
    (hf0 : f 0 = c • (1 : H →L[ℂ] H)) : EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) Ω := by
  have hB := eqOn_const_of_maclaurinCoeff_zero_eq_smul_one (hf.mono hball) hc hf0
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = c • (1 : H →L[ℂ] H) :=
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ hB hz)).frequently
  exact (hf.1.analyticOnNhd_of_completeSpace hΩo).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hΩc (hball (mem_ball_self zero_lt_one)) hfreq

/-- **Banach Schwarz–Pick origin bound**: `‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)` on
`B(0, 1)`. -/
theorem norm_apply_le_schwarzPick_ball {f : ℂ → E} (hf : IsUnitBallHolomorphicOn (ball 0 1) f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  by_cases hfz : f z = 0
  · rw [hfz, norm_zero]; positivity
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector ℂ (f z) (norm_ne_zero_iff.mpr hfz)
  let g : ℂ → ℂ := ℓ ∘ f
  have hg : Complex.IsDiskSchur g := Complex.isDiskSchur_iff.mpr
    ⟨ℓ.differentiable.comp_differentiableOn hf.1, fun w hw ↦
      (ℓ.le_opNorm _).trans <| by rw [hℓ_norm, one_mul]; exact hf.2 w hw⟩
  have hsp := hg.norm_le_add_div_one_add_mul hz
  have hg0 : ‖g 0‖ ≤ ‖f 0‖ := (ℓ.le_opNorm _).trans_eq (by rw [hℓ_norm, one_mul])
  have hgz : ‖g z‖ = ‖f z‖ := by
    dsimp [g]; rw [hℓ_eq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [hgz] at hsp
  refine hsp.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [mul_nonneg (sub_nonneg.mpr hg0) (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]

end BoundedHolomorphic

/-! ### Section 3: Shifted Disks `Ω_γ`, Operator Bohr Majorant, and Subdisk Area -/

section ShiftedDiskAndMajorant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The shifted disk `Ω_γ = { z : ℂ | ‖z + γ / (1 - γ)‖ < 1 / (1 - γ) }`. -/
noncomputable def shiftedDisk (γ : ℝ) : Set ℂ :=
  Metric.ball (-(γ / (1 - γ) : ℂ)) (1 / (1 - γ))

theorem shiftedDisk_def (γ : ℝ) :
    shiftedDisk γ = Metric.ball (-(γ / (1 - γ) : ℂ)) (1 / (1 - γ)) := rfl

@[simp, grind =]
theorem mem_shiftedDisk_iff {γ : ℝ} {z : ℂ} :
    z ∈ shiftedDisk γ ↔ ‖z + (γ / (1 - γ) : ℂ)‖ < 1 / (1 - γ) := by
  simp [shiftedDisk, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]

/-- Affine characterization `z ∈ shiftedDisk γ ↔ ‖(1 - γ) * z + γ‖ < 1` for `γ < 1`. -/
theorem mem_shiftedDisk_iff_norm_affine_lt_one {γ : ℝ} (hγ1 : γ < 1) {z : ℂ} :
    z ∈ shiftedDisk γ ↔ ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖ < 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_ne : (1 - (γ : ℂ)) ≠ 0 := by exact_mod_cast h1γ.ne'
  rw [mem_shiftedDisk_iff, show ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ) =
      ((1 - γ : ℝ) : ℂ) * (z + (γ / (1 - γ) : ℂ)) by push_cast; field_simp [h1γ_ne],
    norm_mul, Complex.norm_of_nonneg h1γ.le, lt_div_iff₀' h1γ]

/-- Every shifted disk `shiftedDisk γ` is open. -/
theorem isOpen_shiftedDisk (γ : ℝ) : IsOpen (shiftedDisk γ) := Metric.isOpen_ball

/-- Every shifted disk `shiftedDisk γ` is convex over `ℝ`. -/
theorem convex_shiftedDisk (γ : ℝ) : Convex ℝ (shiftedDisk γ) := convex_ball _ _

/-- Simple connectedness of `shiftedDisk γ` for `γ < 1`. -/
theorem isSimplyConnected_shiftedDisk {γ : ℝ} (hγ1 : γ < 1) :
    IsSimplyConnected (shiftedDisk γ) := by
  have h0 : -(γ / (1 - γ) : ℂ) ∈ shiftedDisk γ := by
    rw [shiftedDisk_def]; exact Metric.mem_ball_self (div_pos one_pos (sub_pos.mpr hγ1))
  have : ContractibleSpace (shiftedDisk γ) := (convex_shiftedDisk γ).contractibleSpace ⟨_, h0⟩
  exact SimplyConnectedSpace.ofContractible _

/-- Properness `shiftedDisk γ ≠ Set.univ` in `ℂ`. -/
theorem shiftedDisk_ne_univ (γ : ℝ) : shiftedDisk γ ≠ Set.univ := fun h ↦
  (NormedSpace.unbounded_univ ℂ ℂ) (h ▸ Metric.isBounded_ball)

@[simp]
theorem shiftedDisk_zero : shiftedDisk 0 = Metric.ball (0 : ℂ) 1 := by simp [shiftedDisk]

/-- Inclusion `B(0, 1) ⊆ shiftedDisk γ` for `0 ≤ γ < 1`. -/
theorem ball_zero_one_subset_shiftedDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Metric.ball (0 : ℂ) 1 ⊆ shiftedDisk γ := fun z hz ↦ by
  rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ1]
  have hlt := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (sub_pos.mpr hγ1)
  calc ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖ ≤ ‖((1 - γ : ℝ) : ℂ) * z‖ + ‖(γ : ℂ)‖ :=
        norm_add_le _ _
    _ = (1 - γ) * ‖z‖ + γ := by
        rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hγ1.le), Complex.norm_of_nonneg hγ0]
    _ < 1 := by linarith

/-- The origin belongs to `shiftedDisk γ` for `0 ≤ γ < 1`. -/
theorem zero_mem_shiftedDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : (0 : ℂ) ∈ shiftedDisk γ :=
  ball_zero_one_subset_shiftedDisk hγ0 hγ1 (mem_ball_self zero_lt_one)

/-- Monotonicity `shiftedDisk γ₁ ⊆ shiftedDisk γ₂` for `γ₁ ≤ γ₂ < 1`. -/
theorem shiftedDisk_mono {γ₁ γ₂ : ℝ} (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    shiftedDisk γ₁ ⊆ shiftedDisk γ₂ := fun z hz ↦ by
  have hγ₁1 : γ₁ < 1 := hγ₁₂.trans_lt hγ₂
  rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ₁1] at hz
  rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ₂]
  have h1γ₁ : 0 < 1 - γ₁ := sub_pos.mpr hγ₁1
  have hne : (1 - (γ₁ : ℂ)) ≠ 0 := by exact_mod_cast h1γ₁.ne'
  have hq1 : 0 < (1 - γ₂) / (1 - γ₁) := div_pos (sub_pos.mpr hγ₂) h1γ₁
  have hq2 : 0 ≤ (γ₂ - γ₁) / (1 - γ₁) := div_nonneg (sub_nonneg.mpr hγ₁₂) h1γ₁.le
  have hlt := mul_lt_mul_of_pos_left hz hq1
  rw [show ((1 - γ₂ : ℝ) : ℂ) * z + (γ₂ : ℂ) =
      (((1 - γ₂) / (1 - γ₁) : ℝ) : ℂ) * (((1 - γ₁ : ℝ) : ℂ) * z + (γ₁ : ℂ)) +
        (((γ₂ - γ₁) / (1 - γ₁) : ℝ) : ℂ) by push_cast; field_simp [hne]; ring]
  calc ‖(((1 - γ₂) / (1 - γ₁) : ℝ) : ℂ) * (((1 - γ₁ : ℝ) : ℂ) * z + (γ₁ : ℂ)) +
        (((γ₂ - γ₁) / (1 - γ₁) : ℝ) : ℂ)‖
      ≤ ((1 - γ₂) / (1 - γ₁)) * ‖((1 - γ₁ : ℝ) : ℂ) * z + (γ₁ : ℂ)‖ + (γ₂ - γ₁) / (1 - γ₁) :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_of_nonneg hq1.le,
          Complex.norm_of_nonneg hq2])
    _ < ((1 - γ₂) / (1 - γ₁)) * 1 + (γ₂ - γ₁) / (1 - γ₁) := by linarith
    _ = 1 := by field_simp [h1γ₁.ne']; ring

/-- Operator Bohr majorant `M_f(r) = ∑' n, ‖maclaurinCoeff f n‖ * r ^ n`. -/
noncomputable def opBohrMajorant (f : ℂ → E) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖maclaurinCoeff f n‖ * r ^ n

theorem opBohrMajorant_def (f : ℂ → E) (r : ℝ) :
    opBohrMajorant f r = ∑' n : ℕ, ‖maclaurinCoeff f n‖ * r ^ n := rfl

@[simp, grind =]
theorem opBohrMajorant_zero (f : ℂ → E) : opBohrMajorant f 0 = ‖f 0‖ := by
  rw [opBohrMajorant_def, show (fun n : ℕ ↦ ‖maclaurinCoeff f n‖ * (0 : ℝ) ^ n) =
    fun n ↦ if n = 0 then ‖f 0‖ else 0 from funext fun n ↦ by cases n <;> simp, tsum_ite_eq]

/-- Non-negativity of `opBohrMajorant f r` for `0 ≤ r`. -/
theorem opBohrMajorant_nonneg (f : ℂ → E) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ opBohrMajorant f r :=
  tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr n)

/-- Congruence of `opBohrMajorant` for functions agreeing on `B(0, 1)`. -/
theorem opBohrMajorant_congr {f₁ f₂ : ℂ → E} (h : EqOn f₁ f₂ (ball 0 1)) (r : ℝ) :
    opBohrMajorant f₁ r = opBohrMajorant f₂ r := by
  simp_rw [opBohrMajorant_def, maclaurinCoeff_congr h]

/-- Radial monotonicity of `opBohrMajorant f` on `[0, 1)`. -/
theorem opBohrMajorant_mono [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    opBohrMajorant f r₁ ≤ opBohrMajorant f r₂ :=
  (summable_norm_maclaurinCoeff_mul_pow hf hr₁ (hr₁₂.trans_lt hr₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ n) (norm_nonneg _))
    (summable_norm_maclaurinCoeff_mul_pow hf (hr₁.trans hr₁₂) hr₂)

/-- Decomposition `opBohrMajorant f r = ‖f 0‖ + ∑' n, ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1)`. -/
theorem opBohrMajorant_eq_norm_zero_add_tsum [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    opBohrMajorant f r = ‖f 0‖ + ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1) := by
  rw [opBohrMajorant_def, (summable_norm_maclaurinCoeff_mul_pow hf hr0 hr1).tsum_eq_zero_add]; simp

/-- Pointwise dominance `‖f z‖ ≤ opBohrMajorant f ‖z‖` on `B(0, 1)`. -/
theorem norm_apply_le_opBohrMajorant [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ opBohrMajorant f ‖z‖ := by
  have hs : Summable fun n : ℕ ↦ ‖z ^ n • maclaurinCoeff f n‖ :=
    (summable_norm_maclaurinCoeff_mul_pow hf (norm_nonneg z) (mem_ball_zero_iff.mp hz)).congr
      fun n ↦ by rw [norm_smul, norm_pow, mul_comm]
  rw [← (hasSum_maclaurinCoeff hf hz).tsum_eq, opBohrMajorant_def]
  exact (norm_tsum_le_tsum_norm hs).trans_eq
    (tsum_congr fun n ↦ by rw [norm_smul, norm_pow, mul_comm])

/-- Compatibility between `opBohrMajorant` on scalar functions and `Complex.bohrMajorantSum`. -/
theorem opBohrMajorant_eq_bohrMajorantSum (f : ℂ → ℂ) (r : ℝ) :
    opBohrMajorant f r = Complex.bohrMajorantSum f r := by
  simp_rw [opBohrMajorant_def, Complex.bohrMajorantSum_def, maclaurinCoeff_eq_taylorCoeffZero]

/-- Normalized subdisk area functional `∑' n, n * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n)`. -/
noncomputable def opSubdiskArea (f : ℂ → E) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n)

theorem opSubdiskArea_def (f : ℂ → E) (r : ℝ) :
    opSubdiskArea f r = ∑' n : ℕ, (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 * r ^ (2 * n) := rfl

@[simp, grind =]
theorem opSubdiskArea_zero (f : ℂ → E) : opSubdiskArea f 0 = 0 := by
  rw [opSubdiskArea_def, show (fun n : ℕ ↦ (n : ℝ) * ‖maclaurinCoeff f n‖ ^ 2 * (0 : ℝ) ^ (2 * n)) =
    fun _ ↦ 0 from funext fun n ↦ by cases n <;> simp, tsum_zero]

@[simp, grind =]
theorem opSubdiskArea_neg (f : ℂ → E) (r : ℝ) :
    opSubdiskArea f (-r) = opSubdiskArea f r := by
  rw [opSubdiskArea_def, opSubdiskArea_def]
  congr 1; ext n; rw [pow_mul, neg_sq, ← pow_mul]

/-- Non-negativity of `opSubdiskArea f r` for all `r : ℝ`. -/
theorem opSubdiskArea_nonneg (f : ℂ → E) (r : ℝ) : 0 ≤ opSubdiskArea f r :=
  tsum_nonneg fun n ↦ by rw [mul_comm 2 n, pow_mul]; positivity

/-- Congruence of `opSubdiskArea` for functions agreeing on `B(0, 1)`. -/
theorem opSubdiskArea_congr {f₁ f₂ : ℂ → E} (h : EqOn f₁ f₂ (ball 0 1)) (r : ℝ) :
    opSubdiskArea f₁ r = opSubdiskArea f₂ r := by
  simp_rw [opSubdiskArea_def, maclaurinCoeff_congr h]

/-- Radial monotonicity of `opSubdiskArea f` on `[0, 1)`. -/
theorem opSubdiskArea_mono [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    opSubdiskArea f r₁ ≤ opSubdiskArea f r₂ :=
  (summable_mul_norm_maclaurinCoeff_sq_mul_pow hf hr₁ (hr₁₂.trans_lt hr₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ (2 * n)) (by positivity))
    (summable_mul_norm_maclaurinCoeff_sq_mul_pow hf (hr₁.trans hr₁₂) hr₂)

/-- Positive-index series representation of `opSubdiskArea f r` on `[0, 1)`. -/
theorem opSubdiskArea_eq_tsum_succ [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    opSubdiskArea f r =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
  rw [opSubdiskArea_def, (summable_mul_norm_maclaurinCoeff_sq_mul_pow hf hr0 hr1).tsum_eq_zero_add]
  simp

/-- Closed-form upper bound `opSubdiskArea f r ≤ C ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2` under uniform
coefficient bounds `‖maclaurinCoeff f (n + 1)‖ ≤ C`. -/
theorem opSubdiskArea_le_of_coeff_bound [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {C : ℝ}
    (hcoeff : ∀ n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ≤ C) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    opSubdiskArea f r ≤ C ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 := by
  have hr2_lt : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr0 hr1 two_ne_zero
  rw [opSubdiskArea_eq_tsum_succ hf hr0 hr1]
  have hs := (summable_nat_add_iff 1).mpr (summable_mul_norm_maclaurinCoeff_sq_mul_pow hf hr0 hr1)
  refine (hs.tsum_le_tsum (fun n ↦ ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one 1 hr2_lt).mul_left (C ^ 2 * r ^ 2))).trans_eq
    (by rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 hr2_lt, mul_one_div])
  have hsq : ‖maclaurinCoeff f (n + 1)‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hcoeff n) 2
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) =
      ‖maclaurinCoeff f (n + 1)‖ ^ 2 * (r ^ 2 * (((n : ℝ) + 1) * (r ^ 2) ^ n)) by
      rw [mul_add, mul_one, pow_add, pow_mul]; ring,
    show (C ^ 2 * r ^ 2) * (((n : ℝ) + 1) * (r ^ 2) ^ n) =
      C ^ 2 * (r ^ 2 * (((n : ℝ) + 1) * (r ^ 2) ^ n)) by ring]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Compatibility between `opSubdiskArea` on scalar functions and `Complex.diskDirichletArea / π`.
-/
theorem opSubdiskArea_eq_diskDirichletArea_div_pi {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    opSubdiskArea f r = Complex.diskDirichletArea f r / Real.pi := by
  rw [Complex.diskDirichletArea_div_pi_eq_tsum hf ⟨hr0, hr1⟩, opSubdiskArea_def]
  simp_rw [maclaurinCoeff_eq_taylorCoeffZero]

end ShiftedDiskAndMajorant

/-! ### Section 4: Extremal Scalar-Times-Identity Möbius Operators -/

section ExtremalMoebius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Extremal additive Möbius operator `z ↦ ((a + z) / (1 + a * z)) • 1`. -/
noncomputable def diskMoebiusOp (a : ℝ) (z : ℂ) : H →L[ℂ] H :=
  (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)

theorem diskMoebiusOp_def (a : ℝ) (z : ℂ) :
    (diskMoebiusOp a z : H →L[ℂ] H) = (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H) :=
  rfl

@[simp, grind =]
theorem diskMoebiusOp_zero (a : ℝ) : (diskMoebiusOp a 0 : H →L[ℂ] H) = (a : ℂ) • 1 := by
  simp [diskMoebiusOp]

/-- Extremal subtractive Möbius operator `z ↦ ((a - z) / (1 - a * z)) • 1`. -/
noncomputable def diskMoebiusSubOp (a : ℝ) (z : ℂ) : H →L[ℂ] H :=
  (((a : ℂ) - z) / (1 - (a : ℂ) * z)) • (1 : H →L[ℂ] H)

theorem diskMoebiusSubOp_def (a : ℝ) (z : ℂ) :
    (diskMoebiusSubOp a z : H →L[ℂ] H) =
      (((a : ℂ) - z) / (1 - (a : ℂ) * z)) • (1 : H →L[ℂ] H) := rfl

@[simp, grind =]
theorem diskMoebiusSubOp_zero (a : ℝ) : (diskMoebiusSubOp a 0 : H →L[ℂ] H) = (a : ℂ) • 1 := by
  simp [diskMoebiusSubOp]

/-- Extremal Möbius operator on `shiftedDisk γ`: `z ↦ diskMoebiusSubOp a ((1 - γ) * z + γ)`. -/
noncomputable def shiftedMoebiusOp (γ a : ℝ) (z : ℂ) : H →L[ℂ] H :=
  diskMoebiusSubOp a (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ))

theorem shiftedMoebiusOp_def (γ a : ℝ) (z : ℂ) :
    (shiftedMoebiusOp γ a z : H →L[ℂ] H) =
      diskMoebiusSubOp a (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) := rfl

/-- `diskMoebiusOp a` belongs to `IsUnitBallHolomorphicOn (B(0, 1))` for `|a| < 1`. -/
theorem isUnitBallHolomorphicOn_diskMoebiusOp {a : ℝ} (ha : |a| < 1) :
    IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) (diskMoebiusOp (H := H) a) := by
  have hsc := Complex.isDiskSchur_diskMoebiusAdd (abs_le.mp ha.le)
  rw [show (diskMoebiusOp (H := H) a) = fun z ↦ Complex.diskMoebiusAdd a z • (1 : H →L[ℂ] H) from
    funext fun z ↦ by rw [diskMoebiusOp_def, Complex.diskMoebiusAdd_apply]]
  refine ⟨hsc.differentiableOn.smul_const (1 : H →L[ℂ] H), fun z hz ↦ ?_⟩
  rw [norm_smul]
  exact (mul_le_mul (hsc.norm_le_one hz) ContinuousLinearMap.norm_id_le (norm_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- `diskMoebiusSubOp a` belongs to `IsUnitBallHolomorphicOn (B(0, 1))` for `|a| < 1`. -/
theorem isUnitBallHolomorphicOn_diskMoebiusSubOp {a : ℝ} (ha : |a| < 1) :
    IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) (diskMoebiusSubOp (H := H) a) := by
  have hsc := Complex.isDiskSchur_diskMoebiusSub (abs_le.mp ha.le)
  rw [show (diskMoebiusSubOp (H := H) a) = fun z ↦ Complex.diskMoebiusSub a z • (1 : H →L[ℂ] H)
    from funext fun z ↦ by rw [diskMoebiusSubOp_def, Complex.diskMoebiusSub_apply]]
  refine ⟨hsc.differentiableOn.smul_const (1 : H →L[ℂ] H), fun z hz ↦ ?_⟩
  rw [norm_smul]
  exact (mul_le_mul (hsc.norm_le_one hz) ContinuousLinearMap.norm_id_le (norm_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- `shiftedMoebiusOp γ a` belongs to `IsUnitBallHolomorphicOn (shiftedDisk γ)` for `γ < 1` and
`|a| < 1`. -/
theorem isUnitBallHolomorphicOn_shiftedMoebiusOp {γ a : ℝ} (hγ1 : γ < 1) (ha : |a| < 1) :
    IsUnitBallHolomorphicOn (shiftedDisk γ) (shiftedMoebiusOp (H := H) γ a) :=
  (isUnitBallHolomorphicOn_diskMoebiusSubOp ha).comp_mapsTo
    ((differentiable_id.const_mul _).add_const _).differentiableOn
    fun _ hz ↦ mem_ball_zero_iff.mpr ((mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hz)

/-- Explicit `(n + 1)`-st Maclaurin coefficient of `diskMoebiusOp a` for `|a| < 1`. -/
theorem maclaurinCoeff_diskMoebiusOp_succ {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    maclaurinCoeff (diskMoebiusOp (H := H) a) (n + 1) =
      (((1 - a ^ 2 : ℝ) * (-a) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hsc := Complex.isDiskSchur_diskMoebiusAdd (abs_le.mp ha.le)
  rw [show (diskMoebiusOp (H := H) a) = fun z ↦ Complex.diskMoebiusAdd a z • (1 : H →L[ℂ] H) from
      funext fun z ↦ by rw [diskMoebiusOp_def, Complex.diskMoebiusAdd_apply],
    maclaurinCoeff_smul_const hsc.differentiableOn (1 : H →L[ℂ] H) (n + 1),
    maclaurinCoeff_eq_taylorCoeffZero,
    Complex.taylorCoeffZero_diskMoebiusAdd_succ (abs_lt.mp ha) (Nat.le_add_left 1 n)]
  simp only [Nat.add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_neg]

/-- Zeroth Maclaurin coefficient of `shiftedMoebiusOp γ a`. -/
theorem maclaurinCoeff_shiftedMoebiusOp_zero {γ a : ℝ} :
    maclaurinCoeff (shiftedMoebiusOp (H := H) γ a) 0 =
      (((a - γ) / (1 - a * γ) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  simp [shiftedMoebiusOp, diskMoebiusSubOp]

/-- Explicit `(n + 1)`-st Maclaurin coefficient of `shiftedMoebiusOp γ a` for `0 ≤ γ < 1` and
`|a| < 1`. -/
theorem maclaurinCoeff_shiftedMoebiusOp_succ [CompleteSpace H] {γ a : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ha : |a| < 1) (n : ℕ) :
    maclaurinCoeff (shiftedMoebiusOp (H := H) γ a) (n + 1) =
      (-(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2) *
        (a * (1 - γ) / (1 - a * γ)) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  let a₀ : ℝ := (a - γ) / (1 - a * γ)
  let q : ℝ := a * (1 - γ) / (1 - a * γ)
  let c : ℕ → H →L[ℂ] H := fun k ↦ match k with
    | 0 => (a₀ : ℂ) • (1 : H →L[ℂ] H)
    | m + 1 => (-(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2) * q ^ m : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  have haγ_pos : 0 < 1 - a * γ := by nlinarith [abs_lt.mp ha]
  have hq_lt : |q| < 1 := by
    rw [abs_div, abs_of_pos haγ_pos, div_lt_one haγ_pos, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hγ1.le)]
    rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith [abs_lt.mp ha]
  refine maclaurinCoeff_eq_of_hasSum_ball (f := shiftedMoebiusOp (H := H) γ a) (c := c)
    (fun z hz ↦ ?_) (n + 1)
  have hqz_lt : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg q) (mem_ball_zero_iff.mp hz).le).trans_lt hq_lt
  have hden_ne : 1 - (q : ℂ) * z ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hqz_lt
  have h1aγ_ne : (1 - (a : ℂ) * (γ : ℂ)) ≠ 0 := by exact_mod_cast haγ_pos.ne'
  have hden2_eq : 1 - (a : ℂ) * (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) =
      (1 - (a : ℂ) * (γ : ℂ)) * (1 - (q : ℂ) * z) := by
    dsimp [q]; push_cast; field_simp [h1aγ_ne]; ring
  have hden2_ne : 1 - (a : ℂ) * (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) ≠ 0 :=
    hden2_eq ▸ mul_ne_zero h1aγ_ne hden_ne
  have hsc_id : (((a : ℂ) - (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ))) /
      (1 - (a : ℂ) * (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)))) - (a₀ : ℂ) =
      (-(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ) * z) * (1 - (q : ℂ) * z)⁻¹ := by
    have hinv_eq : (1 - (q : ℂ) * z)⁻¹ =
        (1 - (a : ℂ) * (γ : ℂ)) / (1 - (a : ℂ) * (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ))) := by
      rw [hden2_eq, div_mul_eq_div_div, div_self h1aγ_ne, inv_eq_one_div]
    have ha₀c : (a₀ : ℂ) = ((a : ℂ) - (γ : ℂ)) / (1 - (a : ℂ) * (γ : ℂ)) := by
      dsimp only [a₀]; push_cast; rfl
    have hcoef_c : (((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ) =
        (1 - (a : ℂ) ^ 2) * (1 - (γ : ℂ)) / (1 - (a : ℂ) * (γ : ℂ)) ^ 2 := by
      push_cast; rfl
    rw [hinv_eq, ha₀c, hcoef_c]
    field_simp [hden2_ne, h1aγ_ne]
    push_cast
    ring
  have hshift : HasSum (fun m : ℕ ↦ z ^ (m + 1) • c (m + 1))
      (shiftedMoebiusOp (H := H) γ a z - c 0) :=
    (((hasSum_geometric_of_norm_lt_one hqz_lt).mul_left
      (-(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ) * z)).smul_const (1 : H →L[ℂ] H)
      ).congr_fun (fun m ↦ by
        simp only [c, smul_smul, mul_pow, pow_succ]; congr 1; push_cast; ring)
      |>.trans_eq (by rw [← hsc_id, sub_smul, shiftedMoebiusOp_def, diskMoebiusSubOp_def])
  exact (hasSum_nat_add_iff' (f := fun k ↦ z ^ k • c k) 1).mp
    (by simpa [c, Finset.sum_range_one] using hshift)

/-- Closed-form Bohr majorant series of `shiftedMoebiusOp γ a` for `0 ≤ γ ≤ a < 1` and
`0 ≤ r < 1`. -/
theorem opBohrMajorant_shiftedMoebiusOp [CompleteSpace H] [Nontrivial H] {γ a r : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha0 : γ ≤ a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    opBohrMajorant (shiftedMoebiusOp (H := H) γ a) r =
      (a - γ) / (1 - a * γ) +
        ((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2) * r / (1 - a * (1 - γ) / (1 - a * γ) * r) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have haγ_pos : 0 < 1 - a * γ := by nlinarith
  have hdiff := ((isUnitBallHolomorphicOn_shiftedMoebiusOp (H := H) hγ1 ha_abs).mono
    (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  rw [opBohrMajorant_eq_norm_zero_add_tsum hdiff hr0 hr1, shiftedMoebiusOp_def]
  have h0 : ‖(diskMoebiusSubOp (H := H) a (((1 - γ : ℝ) : ℂ) * 0 + (γ : ℂ)))‖ =
      (a - γ) / (1 - a * γ) := by
    rw [show diskMoebiusSubOp (H := H) a (((1 - γ : ℝ) : ℂ) * 0 + (γ : ℂ)) =
        (((a - γ) / (1 - a * γ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H by
          simp [diskMoebiusSubOp]; rfl,
      norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Complex.norm_of_nonneg (div_nonneg (sub_nonneg.mpr ha0) haγ_pos.le)]
  rw [h0]
  congr 1
  have hq0 : 0 ≤ a * (1 - γ) / (1 - a * γ) := mul_nonneg (mul_nonneg (hγ0.trans ha0)
    (sub_nonneg.mpr hγ1.le)) (inv_nonneg.mpr haγ_pos.le)
  have hqr_lt : a * (1 - γ) / (1 - a * γ) * r < 1 :=
    (mul_le_of_le_one_right hq0 hr1.le).trans_lt ((div_lt_one haγ_pos).mpr (by nlinarith))
  have hterm :
      (fun n : ℕ ↦ ‖maclaurinCoeff (shiftedMoebiusOp (H := H) γ a) (n + 1)‖ * r ^ (n + 1)) =
      fun n : ℕ ↦ (((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2) * r) *
        ((a * (1 - γ) / (1 - a * γ)) * r) ^ n := funext fun n ↦ by
    rw [maclaurinCoeff_shiftedMoebiusOp_succ hγ0 hγ1 ha_abs n, norm_smul,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl, ContinuousLinearMap.norm_id,
      mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by nlinarith [abs_lt.mp ha_abs])
        (sub_nonneg.mpr hγ1.le)) (sq_nonneg _)) (pow_nonneg hq0 n)), mul_pow, pow_succ]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hq0 hr0) hqr_lt, ← div_eq_mul_inv]

end ExtremalMoebius

end Papers.arxiv_2411_04000
