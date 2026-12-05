module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.PathTrackingBridge

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Uniform Hausdorff Convergence of `algoMBox` to `exactAlgoMBox`

Formalizes the uniform convergence bound `algoMBox → exactAlgoMBox` of order
`O(realIntervalDist T S + u)` over bounded `(T, S, x, r, r⁻¹, A)`
(`vecBoxDist_algoMBox_exactAlgoMBox_le`), supporting Eq. (19) and termination in `thm:track` and
`thm:track:fast`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section UniformAlgoMBoxConvergence

private lemma realIntervalDist_abs_hi_le {P Q : RealInterval} :
    P.abs.hi ≤ Q.abs.hi + realIntervalDist P Q := by
  have hlo : |P.lo - Q.lo| ≤ realIntervalDist P Q := by
    rw [realIntervalDist_def]; exact le_max_left _ _
  have hhi : |P.hi - Q.hi| ≤ realIntervalDist P Q := by
    rw [realIntervalDist_def]; exact le_max_right _ _
  have hqlo : |Q.lo| ≤ Q.abs.hi := RealInterval.abs_le_of_mem Q.mem_lo
  have hqhi : |Q.hi| ≤ Q.abs.hi := RealInterval.abs_le_of_mem Q.mem_hi
  rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le (by linarith [abs_sub_abs_le_abs_sub P.lo Q.lo])
    (by linarith [abs_sub_abs_le_abs_sub P.hi Q.hi])

private lemma vecBoxNorm_le_vecBoxNorm_add_vecBoxDist {n : ℕ}
    (X Y : Fin n → ComplexRectInterval) :
    vecBoxNorm X ≤ vecBoxNorm Y + vecBoxDist X Y := by
  rw [vecBoxNorm_le_iff (add_nonneg (vecBoxNorm_nonneg Y) (vecBoxDist_nonneg X Y))]
  intro i
  have hY := (vecBoxNorm_le_iff (vecBoxNorm_nonneg Y)).mp le_rfl i
  have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl i
  exact ⟨realIntervalDist_abs_hi_le.trans (add_le_add hY.1 hd.1),
    realIntervalDist_abs_hi_le.trans (add_le_add hY.2 hd.2)⟩

private lemma exactEvalBox_uniform_bound {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin n → ComplexRectInterval},
        vecBoxNorm X ≤ R₀ → vecBoxNorm Y ≤ R₀ →
          vecBoxNorm (C.evalBox mInt u hu0 hu1 X) ≤ M ∧
          vecBoxNorm (exactEvalBox C Y) ≤ M ∧
          vecBoxDist (C.evalBox mInt u hu0 hu1 X) (exactEvalBox C Y) ≤
            L * (vecBoxDist X Y + u) := by
  obtain ⟨L, hL0, hL⟩ := vecBoxDist_evalBox_exactEvalBox_le C mInt hR₀
  let Y₀ : Fin n → ComplexRectInterval := fun _ ↦ ComplexRectInterval.singleton 0
  have hY₀_n : vecBoxNorm Y₀ ≤ R₀ := by
    rw [vecBoxNorm_le_iff hR₀]; intro _; simp [Y₀, hR₀]
  have hdist0 : ∀ Z : Fin n → ComplexRectInterval, vecBoxDist Z Y₀ = vecBoxNorm Z := fun Z ↦ by
    refine le_antisymm
      ((vecBoxDist_le_iff (vecBoxNorm_nonneg Z)).mpr fun i ↦ ?_)
      ((vecBoxNorm_le_iff (vecBoxDist_nonneg Z Y₀)).mpr fun i ↦ ?_)
    · have hz := (vecBoxNorm_le_iff (vecBoxNorm_nonneg Z)).mp le_rfl i
      simp only [Y₀, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
        realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Complex.zero_re, Complex.zero_im, sub_zero, RealInterval.abs_hi_eq_max_abs] at hz ⊢
      exact hz
    · have hd := (vecBoxDist_le_iff (vecBoxDist_nonneg Z Y₀)).mp le_rfl i
      simp only [Y₀, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
        realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Complex.zero_re, Complex.zero_im, sub_zero, RealInterval.abs_hi_eq_max_abs] at hd ⊢
      exact hd
  set M₀ := vecBoxNorm (exactEvalBox C Y₀)
  refine ⟨M₀ + L * (R₀ + 1), L, add_nonneg (vecBoxNorm_nonneg _) (mul_nonneg hL0 (by linarith)),
    hL0, fun {u} hu0 hu1 {X Y} hX hY ↦ ?_⟩
  have hx0 : vecBoxDist (C.evalBox mInt u hu0 hu1 X) (exactEvalBox C Y₀) ≤ L * (R₀ + 1) := by
    have h1 := hL hu0 hu1 hX hY₀_n
    rw [hdist0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hL0)
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hy_half := hL hhalf0 hhalf1 hY hY
  have hy_dist0 := hL hhalf0 hhalf1 hY hY₀_n
  have hself : vecBoxDist Y Y = 0 :=
    le_antisymm ((vecBoxDist_le_iff le_rfl).mpr fun i ↦ by
      simp [realIntervalDist_def]) (vecBoxDist_nonneg _ _)
  rw [hself, zero_add] at hy_half
  rw [hdist0] at hy_dist0
  have hy0 : vecBoxDist (exactEvalBox C Y) (exactEvalBox C Y₀) ≤ L * (R₀ + 1) := by
    have htri := vecBoxDist_triangle (exactEvalBox C Y) (C.evalBox mInt (1 / 2) hhalf0 hhalf1 Y)
      (exactEvalBox C Y₀)
    have hsym : vecBoxDist (exactEvalBox C Y) (C.evalBox mInt (1 / 2) hhalf0 hhalf1 Y) =
        vecBoxDist (C.evalBox mInt (1 / 2) hhalf0 hhalf1 Y) (exactEvalBox C Y) :=
      vecBoxDist_comm _ _
    have hadd_L : L * (1 / 2) + L * (vecBoxNorm Y + 1 / 2) ≤ L * (R₀ + 1) := by
      nlinarith [hY, hL0]
    linarith
  exact ⟨(vecBoxNorm_le_vecBoxNorm_add_vecBoxDist _ _).trans (by linarith),
    (vecBoxNorm_le_vecBoxNorm_add_vecBoxDist _ _).trans (by linarith), hL hu0 hu1 hX hY⟩

private lemma realInterval_abs_hi_exactMul_le {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) {I J : RealInterval}
    (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) : (I.mul J).abs.hi ≤ M₁ * M₂ := by
  have h1 := (RealInterval.abs_le_of_mem I.mem_lo).trans hI
  have h2 := (RealInterval.abs_le_of_mem I.mem_hi).trans hI
  have h3 := (RealInterval.abs_le_of_mem J.mem_lo).trans hJ
  have h4 := (RealInterval.abs_le_of_mem J.mem_hi).trans hJ
  have hp : ∀ a b, |a| ≤ M₁ → |b| ≤ M₂ → |a * b| ≤ M₁ * M₂ := fun a b ha hb ↦ by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM₁
  have p1 := hp _ _ h1 h3; have p2 := hp _ _ h1 h4
  have p3 := hp _ _ h2 h3; have p4 := hp _ _ h2 h4
  rw [abs_le] at p1 p2 p3 p4
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.mul_lo, RealInterval.mul_hi]
  have hlo_le : Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi))
      (Min.min (I.hi * J.lo) (I.hi * J.hi)) ≤ M₁ * M₂ :=
    (min_le_left _ _).trans ((min_le_left _ _).trans p1.2)
  have hhi_ge : -(M₁ * M₂) ≤ Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
      (Max.max (I.hi * J.lo) (I.hi * J.hi)) :=
    p1.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  exact max_le (abs_le.mpr ⟨le_min (le_min p1.1 p2.1) (le_min p3.1 p4.1), hlo_le⟩)
    (abs_le.mpr ⟨hhi_ge, max_le (max_le p1.2 p2.2) (max_le p3.2 p4.2)⟩)

private lemma complexBoxNorm_exactAdd_le' {M : ℝ} {Z W : ComplexRectInterval}
    (hZ : complexBoxNorm Z ≤ M) (hW : complexBoxNorm W ≤ M) :
    complexBoxNorm (Z.add W) ≤ 2 * M := by
  have hre : (Z.re.add W.re).abs.hi ≤ 2 * M := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hZl := (RealInterval.abs_le_of_mem Z.re.mem_lo).trans ((le_max_left _ _).trans hZ)
    have hZh := (RealInterval.abs_le_of_mem Z.re.mem_hi).trans ((le_max_left _ _).trans hZ)
    have hWl := (RealInterval.abs_le_of_mem W.re.mem_lo).trans ((le_max_left _ _).trans hW)
    have hWh := (RealInterval.abs_le_of_mem W.re.mem_hi).trans ((le_max_left _ _).trans hW)
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  have him : (Z.im.add W.im).abs.hi ≤ 2 * M := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hZl := (RealInterval.abs_le_of_mem Z.im.mem_lo).trans ((le_max_right _ _).trans hZ)
    have hZh := (RealInterval.abs_le_of_mem Z.im.mem_hi).trans ((le_max_right _ _).trans hZ)
    have hWl := (RealInterval.abs_le_of_mem W.im.mem_lo).trans ((le_max_right _ _).trans hW)
    have hWh := (RealInterval.abs_le_of_mem W.im.mem_hi).trans ((le_max_right _ _).trans hW)
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  rw [complexBoxNorm_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im]
  exact max_le hre him

private lemma complexBoxNorm_exactMul_le' {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (Z.mul W) ≤ 2 * M₁ * M₂ := by
  have hsub {A B : RealInterval} (hA : A.abs.hi ≤ M₁ * M₂) (hB : B.abs.hi ≤ M₁ * M₂) :
      (A.sub B).abs.hi ≤ 2 * M₁ * M₂ := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.sub_lo, RealInterval.sub_hi]
    have hAl := (RealInterval.abs_le_of_mem A.mem_lo).trans hA
    have hAh := (RealInterval.abs_le_of_mem A.mem_hi).trans hA
    have hBl := (RealInterval.abs_le_of_mem B.mem_lo).trans hB
    have hBh := (RealInterval.abs_le_of_mem B.mem_hi).trans hB
    exact max_le ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith))
  have hadd {A B : RealInterval} (hA : A.abs.hi ≤ M₁ * M₂) (hB : B.abs.hi ≤ M₁ * M₂) :
      (A.add B).abs.hi ≤ 2 * M₁ * M₂ := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
    have hAl := (RealInterval.abs_le_of_mem A.mem_lo).trans hA
    have hAh := (RealInterval.abs_le_of_mem A.mem_hi).trans hA
    have hBl := (RealInterval.abs_le_of_mem B.mem_lo).trans hB
    have hBh := (RealInterval.abs_le_of_mem B.mem_hi).trans hB
    exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
  rw [complexBoxNorm_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im]
  exact max_le
    (hsub (realInterval_abs_hi_exactMul_le hM₁ ((le_max_left _ _).trans hZ)
        ((le_max_left _ _).trans hW))
      (realInterval_abs_hi_exactMul_le hM₁ ((le_max_right _ _).trans hZ)
        ((le_max_right _ _).trans hW)))
    (hadd (realInterval_abs_hi_exactMul_le hM₁ ((le_max_left _ _).trans hZ)
        ((le_max_right _ _).trans hW))
      (realInterval_abs_hi_exactMul_le hM₁ ((le_max_right _ _).trans hZ)
        ((le_max_left _ _).trans hW)))

private lemma boxCSum_exact_bounds {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (m : ℕ) {M : ℝ} (_ : 0 ≤ M) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {f g : Fin m → ComplexRectInterval} {d : ℝ},
        0 ≤ d → (∀ j, complexBoxNorm (f j) ≤ M) → (∀ j, complexBoxNorm (g j) ≤ M) →
          (∀ j, complexBoxDist (f j) (g j) ≤ d) →
          complexBoxNorm (mInt.boxCSum u hu0 hu1 m f) ≤ B ∧
          complexBoxNorm (exactBoxCSum m g) ≤ B ∧
          complexBoxDist (mInt.boxCSum u hu0 hu1 m f) (exactBoxCSum m g) ≤ L * (d + u) := by
  induction m with
  | zero =>
    refine ⟨0, 0, le_rfl, le_rfl, fun {u} hu0 hu1 {f g _} _ _ _ _ ↦ ?_⟩
    have h1 : mInt.boxCSum u hu0 hu1 0 f = ComplexRectInterval.singleton 0 := Fin.foldl_zero _ _
    have h2 : exactBoxCSum 0 g = ComplexRectInterval.singleton 0 := Fin.foldl_zero _ _
    rw [h1, h2]
    have h0 : complexBoxNorm (ComplexRectInterval.singleton 0) = 0 := by
      rw [complexBoxNorm_singleton]; simp
    have hd0 : complexBoxDist (ComplexRectInterval.singleton 0)
        (ComplexRectInterval.singleton 0) = 0 := by
      rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
    rw [h0, hd0]; exact ⟨le_rfl, le_rfl, by rw [zero_mul]⟩
  | succ k ih =>
    obtain ⟨Bk, Lk, hBk, hLk, hk⟩ := ih
    set C := max 1 (max Bk M); have hC1 : 1 ≤ C := le_max_left _ _
    refine ⟨3 * C, Lk + 1 + C, by positivity, by positivity, ?_⟩
    intro u hu0 hu1 f g d hd hfn hgn hdist
    obtain ⟨ha1, ha2, had⟩ := hk hu0 hu1 hd (fun j ↦ hfn j.castSucc) (fun j ↦ hgn j.castSucc)
      (fun j ↦ hdist j.castSucc)
    have hs1 : mInt.boxCSum u hu0 hu1 (k + 1) f =
        mInt.boxCAdd u hu0 hu1 (mInt.boxCSum u hu0 hu1 k (fun j ↦ f j.castSucc))
          (f (Fin.last k)) := Fin.foldl_succ_last _ _
    have hs2 : exactBoxCSum (k + 1) g =
        (exactBoxCSum k (fun j ↦ g j.castSucc)).add (g (Fin.last k)) :=
      Fin.foldl_succ_last _ _
    have haC1 := ha1.trans ((le_max_left Bk M).trans (le_max_right 1 _))
    have haC2 := ha2.trans ((le_max_left Bk M).trans (le_max_right 1 _))
    have hfC := (hfn (Fin.last k)).trans ((le_max_right Bk M).trans (le_max_right 1 _))
    have hgC := (hgn (Fin.last k)).trans ((le_max_right Bk M).trans (le_max_right 1 _))
    rw [hs1, hs2]
    refine ⟨complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hC1 haC1 hfC,
      (complexBoxNorm_exactAdd_le' haC2 hgC).trans (by linarith), ?_⟩
    have hadd := complexBoxDist_boxCAdd_exact_le mInt hu0 hu1 hC1
      (Z₂ := exactBoxCSum k (fun j ↦ g j.castSucc)) (W₂ := g (Fin.last k)) haC1 hfC
    have h0 : 0 ≤ C * d := mul_nonneg (by linarith) hd
    linarith [hdist (Fin.last k)]

/-- Uniform convergence `algoMBox → exactAlgoMBox` of order `O(realIntervalDist T S + u)` over
bounded `(T, S, x, r, r⁻¹, A)`. -/
theorem vecBoxDist_algoMBox_exactAlgoMBox_le {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (R_x R_r R_inv R_A H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {T S : RealInterval} {x : Fin n → ℂ}
      {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ},
      T.abs.hi ≤ H₀ → S.abs.hi ≤ H₀ → realInfNorm x ≤ R_x → 0 < r → r ≤ R_r → r⁻¹ ≤ R_inv →
      realInfMatNorm A ≤ R_A →
        vecBoxDist
          (algoMBox mInt u hu0 hu1 (paramEvalBox F_circ mInt u hu0 hu1 T)
            (paramEvalJacBox F_circ mInt u hu0 hu1 T) x r A)
          (exactAlgoMBox F_circ S x r A) ≤ L * (realIntervalDist T S + u) := by
  set Rx := max 0 R_x; set Rr := max 1 R_r; set Rinv := max 1 R_inv; set RA := max 0 R_A
  set Mc := max 1 (max Rx (2 * Rr + 1)); set Rc := Rx + 2 * Rr + 1 + Mc; set Lc := Rr + Mc
  set R_in := max H₀ Rc
  have hRin0 : 0 ≤ R_in := le_trans hH₀ (le_max_left _ _)
  obtain ⟨Mf, Lf, hMf0, hLf0, hf_bd⟩ := exactEvalBox_uniform_bound F_circ mInt hRin0
  have hjac_ex : ∀ j : Fin n, ∃ Mj Lj : ℝ, 0 ≤ Mj ∧ 0 ≤ Lj ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {X Y : Fin (n + 1) → ComplexRectInterval},
        vecBoxNorm X ≤ R_in → vecBoxNorm Y ≤ R_in →
          vecBoxNorm ((F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1 X) ≤ Mj ∧
          vecBoxNorm (exactEvalBox (F_circ.partialCircuit (Fin.succ j)) Y) ≤ Mj ∧
          vecBoxDist ((F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1 X)
            (exactEvalBox (F_circ.partialCircuit (Fin.succ j)) Y) ≤
              Lj * (vecBoxDist X Y + u) :=
    fun j ↦ exactEvalBox_uniform_bound (F_circ.partialCircuit (Fin.succ j)) mInt hRin0
  choose Mjs Ljs hMjs0 hLjs0 hjs_bd using hjac_ex
  set Mdf := ∑ j : Fin n, Mjs j; set Ldf := ∑ j : Fin n, Ljs j
  have hMdf0 : 0 ≤ Mdf := Finset.sum_nonneg fun j _ ↦ hMjs0 j
  have hLdf0 : 0 ≤ Ldf := Finset.sum_nonneg fun j _ ↦ hLjs0 j
  set P_Af := max 1 (RA * Mf); set M_Af := 3 * (RA * Mf + P_Af)
  set K_Af := 2 * RA * Lf + (4 * P_Af + 2 * (RA * Mf + P_Af))
  obtain ⟨B_Af, L_Af, hBAf0, hLAf0, hsum_Af⟩ :=
    boxCSum_exact_bounds mInt n (by positivity : 0 ≤ M_Af)
  set P_e := max 1 (2 * Rinv * B_Af); set B_e := 3 * (2 * Rinv * B_Af + P_e)
  set L_e := 4 * Rinv * (L_Af * (K_Af + 1)) + B_Af * Rinv + P_e
  set P_Adf := max 1 (RA * Mdf); set M_Adf := 3 * (RA * Mdf + P_Adf)
  set K_Adf := 2 * RA * (Ldf * (Lc + 1)) + (4 * P_Adf + 2 * (RA * Mdf + P_Adf))
  obtain ⟨B_Adf, L_Adf, hBAdf0, hLAdf0, hsum_Adf⟩ :=
    boxCSum_exact_bounds mInt n (by positivity : 0 ≤ M_Adf)
  set M_sub := max 1 B_Adf; set B_del := 3 * M_sub; set L_del := L_Adf * (K_Adf + 1) + M_sub
  set P_delB := max 1 B_del; set M_delB := 3 * (B_del + P_delB)
  set K_delB := 2 * L_del + (4 * P_delB + 2 * (B_del + P_delB))
  obtain ⟨B_dB, L_dB, hBdB0, hLdB0, hsum_dB⟩ :=
    boxCSum_exact_bounds mInt n (by positivity : 0 ≤ M_delB)
  set M_tot := max 1 (max B_e B_dB)
  set L_tot := L_e + L_dB * (K_delB + 1) + M_tot
  refine ⟨L_tot, by positivity, fun {u} hu0 hu1 {T S x r A} hT hS hx hr0 hrr hrinv hA ↦ ?_⟩
  have hRx : realInfNorm x ≤ Rx := hx.trans (le_max_right _ _)
  have hRr : r ≤ Rr := hrr.trans (le_max_right _ _)
  have hRinv : r⁻¹ ≤ Rinv := hrinv.trans (le_max_right _ _)
  have hRA : realInfMatNorm A ≤ RA := hA.trans (le_max_right _ _)
  have hRr1 : 1 ≤ Rr := le_max_left _ _
  have hMc1 : 1 ≤ Mc := le_max_left _ _
  have hTS_nn : 0 ≤ realIntervalDist T S := realIntervalDist_nonneg T S
  have hunitN : ∀ j : Fin n, complexBoxNorm (unitVecBox n j) ≤ 1 := fun j ↦ by
    rw [show unitVecBox n j = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ from rfl,
      complexBoxNorm_def]; simp
  have hA_n : ∀ i j : Fin n, complexBoxNorm (singletonMatBox A i j) ≤ RA := fun i j ↦
    (singleton_complexBoxNorm_le_mat A i j).trans hRA
  have hx_n : ∀ i : Fin n, complexBoxNorm (singletonVecBox x i) ≤ Rx := fun i ↦ by
    have hn := (vecBoxNorm_le_iff (vecBoxNorm_nonneg (singletonVecBox x))).mp le_rfl i
    rw [vecBoxNorm_singletonVecBox] at hn; rw [complexBoxNorm_def]
    exact (max_le hn.1 hn.2).trans hRx
  have hxs_rc : vecBoxNorm (singletonVecBox x) ≤ Rc := by
    rw [vecBoxNorm_singletonVecBox]; have : 0 ≤ 2 * Rr + 1 + Mc := by positivity
    exact hRx.trans (by dsimp [Rc]; linarith)
  have hxs_n : vecBoxNorm (singletonVecBox x) ≤ R_in :=
    hxs_rc.trans (le_max_right H₀ Rc)
  have hcons_norm : ∀ {I : RealInterval} {X : Fin n → ComplexRectInterval},
      I.abs.hi ≤ H₀ → vecBoxNorm X ≤ Rc →
        vecBoxNorm (Fin.cons (ComplexRectInterval.ofRealInterval I) X) ≤ R_in := by
    intro I X hI hX; rw [vecBoxNorm_le_iff hRin0]; intro v
    refine Fin.cases (motive := fun w ↦
      (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval I) X w).re.abs.hi ≤ R_in ∧
      (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval I) X w).im.abs.hi ≤ R_in) ?_ ?_ v
    · simp only [Fin.cons_zero, ComplexRectInterval.ofRealInterval_re,
        ComplexRectInterval.ofRealInterval_im]
      exact ⟨hI.trans (le_max_left _ _), by
        rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
          abs_zero, max_self]; exact hRin0⟩
    · intro j
      have hj := (vecBoxNorm_le_iff (by positivity : 0 ≤ Rc)).mp hX j
      exact ⟨hj.1.trans (le_max_right _ _), hj.2.trans (le_max_right _ _)⟩
  have hcons_dist : ∀ (X Y : Fin n → ComplexRectInterval),
      vecBoxDist (Fin.cons (ComplexRectInterval.ofRealInterval T) X)
        (Fin.cons (ComplexRectInterval.ofRealInterval S) Y) ≤
        realIntervalDist T S + vecBoxDist X Y := fun X Y ↦ by
    rw [vecBoxDist_le_iff (add_nonneg hTS_nn (vecBoxDist_nonneg X Y))]; intro v
    refine Fin.cases (motive := fun w ↦
      realIntervalDist (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval T) X w).re
        (Fin.cons (α := fun _ ↦ ComplexRectInterval)
          (ComplexRectInterval.ofRealInterval S) Y w).re ≤
          realIntervalDist T S + vecBoxDist X Y ∧
      realIntervalDist (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.ofRealInterval T) X w).im
        (Fin.cons (α := fun _ ↦ ComplexRectInterval)
          (ComplexRectInterval.ofRealInterval S) Y w).im ≤
          realIntervalDist T S + vecBoxDist X Y) ?_ ?_ v
    · simp only [Fin.cons_zero, ComplexRectInterval.ofRealInterval_re,
        ComplexRectInterval.ofRealInterval_im, realIntervalDist_def]
      refine ⟨le_add_of_nonneg_right (vecBoxDist_nonneg X Y), ?_⟩
      simp only [RealInterval.singleton_lo, RealInterval.singleton_hi, sub_self, abs_zero, max_self]
      exact add_nonneg hTS_nn (vecBoxDist_nonneg X Y)
    · intro j
      simp only [Fin.cons_succ]
      have hj := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl j
      exact ⟨hj.1.trans (le_add_of_nonneg_left hTS_nn),
        hj.2.trans (le_add_of_nonneg_left hTS_nn)⟩
  have hr_abs : (RealInterval.singleton r).abs.hi ≤ Rr := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
      max_self, abs_of_pos hr0]; exact hRr
  have hu_abs : RealInterval.unitInterval.abs.hi ≤ 1 := by
    rw [RealInterval.abs_hi_eq_max_abs]; simp
  have hc_bd : vecBoxNorm (centeredUnitVecBox mInt u hu0 hu1 x r) ≤ Rc ∧
      vecBoxNorm (exactCenteredUnitVecBox x r) ≤ Rc ∧
      vecBoxDist (centeredUnitVecBox mInt u hu0 hu1 x r) (exactCenteredUnitVecBox x r) ≤
        Lc * u := by
    set W₁ := mInt.boxSmulRealInterval u hu0 hu1 (RealInterval.singleton r) unitComplexBox
    set W₂ := ComplexRectInterval.smulReal (RealInterval.singleton r) unitComplexBox
    have hur : unitComplexBox.re = RealInterval.unitInterval := rfl
    have hui : unitComplexBox.im = RealInterval.unitInterval := rfl
    have hW₁_n : complexBoxNorm W₁ ≤ 2 * Rr + 1 := by
      have huc : complexBoxNorm unitComplexBox ≤ 1 := by
        rw [complexBoxNorm_def, hur, hui, max_self, RealInterval.abs_hi_eq_max_abs]; simp
      have hsm := complexBoxNorm_boxSmulReal_bound mInt hu0 hu1 (by positivity) zero_le_one
        hr_abs huc
      have hu_le : max 1 (Rr * 1) * u ≤ Rr := by
        rw [mul_one, max_eq_right hRr1]; exact mul_le_of_le_one_right (by positivity) hu1.le
      linarith
    have hW₂_n : complexBoxNorm W₂ ≤ 2 * Rr + 1 := by
      have hm := realInterval_abs_hi_exactMul_le (by positivity : 0 ≤ Rr) hr_abs hu_abs
      dsimp only [W₂]
      rw [complexBoxNorm_def, ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im,
        hur, hui, max_self]
      linarith
    have hW_dist : complexBoxDist W₁ W₂ ≤ Rr * u := by
      have hre : realIntervalDist W₁.re W₂.re ≤ Rr * u := by
        have hd := mInt.realIntervalDist_boxMul_exact hu0 hu1 (by positivity : 0 ≤ Rr) zero_le_one
          (fun _ hz ↦ (RealInterval.abs_le_of_mem hz).trans hr_abs)
          (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hu_abs)
        rw [mul_one, max_eq_right hRr1] at hd
        exact hd
      dsimp only [W₁, W₂]
      rw [complexBoxDist_def, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im,
        ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im, hur, hui, max_self]
      exact hre
    have hMc_Rx : Rx ≤ Mc := (le_max_left Rx _).trans (le_max_right 1 _)
    have hMc_W : 2 * Rr + 1 ≤ Mc := (le_max_right Rx _).trans (le_max_right 1 _)
    refine ⟨(vecBoxNorm_le_iff (by positivity)).mpr fun i ↦ ?_,
      (vecBoxNorm_le_iff (by positivity)).mpr fun i ↦ ?_,
      (vecBoxDist_le_iff (by positivity)).mpr fun i ↦ ?_⟩
    · have hadd := (cbox_add_bounds mInt hu0 hu1 hMc1 hMc_Rx hMc_W (hx_n i) hW₁_n).1
      have hMu : Mc * u ≤ Mc := mul_le_of_le_one_right (by linarith) hu1.le
      change (mInt.boxCAdd u hu0 hu1 (singletonVecBox x i) W₁).re.abs.hi ≤ Rc ∧
        (mInt.boxCAdd u hu0 hu1 (singletonVecBox x i) W₁).im.abs.hi ≤ Rc
      have hrc : complexBoxNorm (mInt.boxCAdd u hu0 hu1 (singletonVecBox x i) W₁) ≤ Rc :=
        hadd.trans (by linarith)
      rw [complexBoxNorm_def] at hrc
      exact ⟨(le_max_left _ _).trans hrc, (le_max_right _ _).trans hrc⟩
    · change ((singletonVecBox x i).add W₂).re.abs.hi ≤ Rc ∧
        ((singletonVecBox x i).add W₂).im.abs.hi ≤ Rc
      have hrc : complexBoxNorm ((singletonVecBox x i).add W₂) ≤ Rc := by
        have hre : ((singletonVecBox x i).re.add W₂.re).abs.hi ≤ Rc := by
          rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
          have hx1 := (RealInterval.abs_le_of_mem (singletonVecBox x i).re.mem_lo).trans
            ((le_max_left _ _).trans (hx_n i))
          have hx2 := (RealInterval.abs_le_of_mem (singletonVecBox x i).re.mem_hi).trans
            ((le_max_left _ _).trans (hx_n i))
          have hw1 := (RealInterval.abs_le_of_mem W₂.re.mem_lo).trans
            ((le_max_left _ _).trans hW₂_n)
          have hw2 := (RealInterval.abs_le_of_mem W₂.re.mem_hi).trans
            ((le_max_left _ _).trans hW₂_n)
          exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
        have him : ((singletonVecBox x i).im.add W₂.im).abs.hi ≤ Rc := by
          rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
          have hx1 := (RealInterval.abs_le_of_mem (singletonVecBox x i).im.mem_lo).trans
            ((le_max_right _ _).trans (hx_n i))
          have hx2 := (RealInterval.abs_le_of_mem (singletonVecBox x i).im.mem_hi).trans
            ((le_max_right _ _).trans (hx_n i))
          have hw1 := (RealInterval.abs_le_of_mem W₂.im.mem_lo).trans
            ((le_max_right _ _).trans hW₂_n)
          have hw2 := (RealInterval.abs_le_of_mem W₂.im.mem_hi).trans
            ((le_max_right _ _).trans hW₂_n)
          exact max_le ((abs_add_le _ _).trans (by linarith)) ((abs_add_le _ _).trans (by linarith))
        rw [complexBoxNorm_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im]
        exact max_le hre him
      rw [complexBoxNorm_def] at hrc
      exact ⟨(le_max_left _ _).trans hrc, (le_max_right _ _).trans hrc⟩
    · have hd := complexBoxDist_boxCAdd_exact_le mInt hu0 hu1 hMc1 (Z₂ := singletonVecBox x i)
        (W₂ := W₂) ((hx_n i).trans hMc_Rx) (hW₁_n.trans hMc_W)
      have hs0 : complexBoxDist (singletonVecBox x i) (singletonVecBox x i) = 0 := by
        rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
      rw [hs0, zero_add] at hd
      change realIntervalDist (mInt.boxCAdd u hu0 hu1 (singletonVecBox x i) W₁).re
          ((singletonVecBox x i).add W₂).re ≤ Lc * u ∧
        realIntervalDist (mInt.boxCAdd u hu0 hu1 (singletonVecBox x i) W₁).im
          ((singletonVecBox x i).add W₂).im ≤ Lc * u
      have hdt : complexBoxDist (mInt.boxCAdd u hu0 hu1 (singletonVecBox x i) W₁)
          ((singletonVecBox x i).add W₂) ≤ Lc * u :=
        hd.trans (by dsimp [Lc]; linarith)
      rw [complexBoxDist_def] at hdt
      exact ⟨(le_max_left _ _).trans hdt, (le_max_right _ _).trans hdt⟩
  -- Part 1: paramEvalBox vs exactParamEvalBox and e vs exact_e
  have hf_res := hf_bd hu0 hu1 (hcons_norm hT hxs_rc) (hcons_norm hS hxs_rc)
  have hf_dist0 : vecBoxDist (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x))
      (exactParamEvalBox F_circ S (singletonVecBox x)) ≤ Lf * (realIntervalDist T S + u) := by
    rw [paramEvalBox_def]
    refine hf_res.2.2.trans (mul_le_mul_of_nonneg_left ?_ hLf0)
    have h0 := hcons_dist (singletonVecBox x) (singletonVecBox x)
    have hself : vecBoxDist (singletonVecBox x) (singletonVecBox x) = 0 :=
      le_antisymm ((vecBoxDist_le_iff le_rfl).mpr fun i ↦ by
        simp [realIntervalDist_def]) (vecBoxDist_nonneg _ _)
    rw [hself, add_zero] at h0; linarith
  have hAf_term : ∀ i j : Fin n,
      complexBoxNorm (mInt.boxCMul u hu0 hu1 (singletonMatBox A i j)
        (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x) j)) ≤ M_Af ∧
      complexBoxNorm ((singletonMatBox A i j).mul
        (exactParamEvalBox F_circ S (singletonVecBox x) j)) ≤ M_Af ∧
      complexBoxDist (mInt.boxCMul u hu0 hu1 (singletonMatBox A i j)
        (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x) j))
        ((singletonMatBox A i j).mul
          (exactParamEvalBox F_circ S (singletonVecBox x) j)) ≤
          K_Af * (realIntervalDist T S + u) := fun i j ↦ by
    have hfn1 : complexBoxNorm (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x) j) ≤
        Mf := by
      have hn := (vecBoxNorm_le_iff hMf0).mp hf_res.1 j
      rw [complexBoxNorm_def]; exact max_le hn.1 hn.2
    have hfn2 : complexBoxNorm (exactParamEvalBox F_circ S (singletonVecBox x) j) ≤ Mf := by
      have hn := (vecBoxNorm_le_iff hMf0).mp hf_res.2.1 j
      rw [complexBoxNorm_def]; exact max_le hn.1 hn.2
    have hfd : complexBoxDist (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x) j)
        (exactParamEvalBox F_circ S (singletonVecBox x) j) ≤
        Lf * (realIntervalDist T S + u) := by
      have hd := (vecBoxDist_le_iff (mul_nonneg hLf0 (by linarith))).mp hf_dist0 j
      rw [complexBoxDist_def]; exact max_le hd.1 hd.2
    have hd_mul := complexBoxDist_boxCMul_exact_le mInt hu0 hu1 (by positivity) hMf0 (hA_n i j)
      hfn1 (hA_n i j) hfn2
    have hselfA : complexBoxDist (singletonMatBox A i j) (singletonMatBox A i j) = 0 := by
      rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
    rw [hselfA, mul_zero, add_zero] at hd_mul
    have h2RA : 0 ≤ 2 * RA := by positivity
    have hc_mul : 0 ≤ 4 * P_Af + 2 * (RA * Mf + P_Af) := by positivity
    have hcm_le : (4 * P_Af + 2 * (RA * Mf + P_Af)) * u ≤
        (4 * P_Af + 2 * (RA * Mf + P_Af)) * (realIntervalDist T S + u) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) hc_mul
    have hP_nn : 0 ≤ P_Af := by positivity
    refine ⟨complexBoxNorm_boxCMul_bound mInt hu0 hu1 (by positivity) hMf0 (hA_n i j) hfn1,
      (complexBoxNorm_exactMul_le' (by positivity) (hA_n i j) hfn2).trans (by
        linarith [mul_nonneg (by positivity : 0 ≤ RA) hMf0]),
      hd_mul.trans ?_⟩
    have hm1 := mul_le_mul_of_nonneg_left hfd h2RA
    dsimp only [K_Af]; linarith
  have hAf_bd : ∀ i : Fin n,
      complexBoxNorm (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
        (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x)) i) ≤ B_Af ∧
      complexBoxNorm (exactBoxMatMulVec (singletonMatBox A)
        (exactParamEvalBox F_circ S (singletonVecBox x)) i) ≤ B_Af ∧
      complexBoxDist (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
        (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x)) i)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ S (singletonVecBox x)) i) ≤
          L_Af * (K_Af + 1) * (realIntervalDist T S + u) := fun i ↦ by
    have hs := hsum_Af hu0 hu1 (d := K_Af * (realIntervalDist T S + u))
      (mul_nonneg (by positivity) (by linarith))
      (fun j ↦ (hAf_term i j).1) (fun j ↦ (hAf_term i j).2.1)
      (fun j ↦ (hAf_term i j).2.2)
    have hK_step : K_Af * (realIntervalDist T S + u) + u ≤
        (K_Af + 1) * (realIntervalDist T S + u) := by
      have hring : (K_Af + 1) * (realIntervalDist T S + u) =
          K_Af * (realIntervalDist T S + u) + (realIntervalDist T S + u) := by ring
      linarith [hTS_nn]
    have hmul : L_Af * (K_Af * (realIntervalDist T S + u) + u) ≤
        L_Af * ((K_Af + 1) * (realIntervalDist T S + u)) :=
      mul_le_mul_of_nonneg_left hK_step hLAf0
    exact ⟨hs.1, hs.2.1, hs.2.2.trans (hmul.trans_eq (by ring))⟩
  have he_bd : ∀ i : Fin n,
      complexBoxNorm ((boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
        (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
          (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x))) i).neg) ≤ B_e ∧
      complexBoxNorm ((ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
        (exactBoxMatMulVec (singletonMatBox A)
          (exactParamEvalBox F_circ S (singletonVecBox x)) i)).neg) ≤ B_e ∧
      complexBoxDist ((boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
        (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
          (paramEvalBox F_circ mInt u hu0 hu1 T (singletonVecBox x))) i).neg)
        ((ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
          (exactBoxMatMulVec (singletonMatBox A)
            (exactParamEvalBox F_circ S (singletonVecBox x)) i)).neg) ≤
          L_e * (realIntervalDist T S + u) := fun i ↦ by
    set I₁ := mInt.boxInvPos u hu0 hu1 r; set I₂ := RealInterval.singleton r⁻¹
    have hI₁ : I₁.abs.hi ≤ 2 * Rinv := (boxInvPos_abs_wid mInt hu0 hu1 hr0).1.trans (by linarith)
    have hRinv1 : 1 ≤ Rinv := le_max_left _ _
    have hI₂ : I₂.abs.hi ≤ 2 * Rinv := by
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        max_self, abs_of_pos (inv_pos.mpr hr0)]; linarith
    have hI_dist : realIntervalDist I₁ I₂ ≤ Rinv * u := by
      rw [realIntervalDist_def, RealInterval.singleton_lo, RealInterval.singleton_hi]
      exact max_le ((mInt.boxInvPos_bound hu0 hu1 hr0 I₁.lo I₁.mem_lo).trans
          (mul_le_mul_of_nonneg_right hRinv hu0.le))
        ((mInt.boxInvPos_bound hu0 hu1 hr0 I₁.hi I₁.mem_hi).trans
          (mul_le_mul_of_nonneg_right hRinv hu0.le))
    have hneg_norm : ∀ Z : ComplexRectInterval, complexBoxNorm Z.neg = complexBoxNorm Z :=
      fun Z ↦ by simp only [complexBoxNorm_def, ComplexRectInterval.neg_re,
        ComplexRectInterval.neg_im, RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo,
        RealInterval.neg_hi, abs_neg, max_comm]
    have hneg_dist : ∀ Z W : ComplexRectInterval,
        complexBoxDist Z.neg W.neg = complexBoxDist Z W := fun Z W ↦ by
      simp only [complexBoxDist_def, realIntervalDist_def, ComplexRectInterval.neg_re,
        ComplexRectInterval.neg_im, RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg,
        abs_sub_comm W.re.lo, abs_sub_comm W.im.lo, abs_sub_comm W.re.hi, abs_sub_comm W.im.hi,
        max_comm]
    have h_mul {A₁ A₂ : RealInterval} (hA₁ : A₁.abs.hi ≤ B_Af) (hA₂ : A₂.abs.hi ≤ B_Af)
        (hAd : realIntervalDist A₁ A₂ ≤ L_Af * (K_Af + 1) * (realIntervalDist T S + u)) :
        (mInt.boxMul u hu0 hu1 I₁ A₁).abs.hi ≤ B_e ∧
        (I₂.mul A₂).abs.hi ≤ B_e ∧
        realIntervalDist (mInt.boxMul u hu0 hu1 I₁ A₁) (I₂.mul A₂) ≤
          L_e * (realIntervalDist T S + u) := by
      have h1 : (mInt.boxMul u hu0 hu1 I₁ A₁).abs.hi ≤ 2 * Rinv * B_Af + P_e * u :=
        abs_hi_boxMul_le mInt hu0 hu1 (by positivity) hBAf0 hI₁ hA₁
      have hPu : P_e * u ≤ P_e := mul_le_of_le_one_right (by positivity) hu1.le
      have h2 := realInterval_abs_hi_exactMul_le (by positivity : 0 ≤ 2 * Rinv) hI₂ hA₂
      have hd1 : realIntervalDist (mInt.boxMul u hu0 hu1 I₁ A₁) (I₁.mul A₁) ≤ P_e * u :=
        mInt.realIntervalDist_boxMul_exact hu0 hu1 (by positivity) hBAf0
          (fun _ hz ↦ (RealInterval.abs_le_of_mem hz).trans hI₁)
          (fun _ hz ↦ (RealInterval.abs_le_of_mem hz).trans hA₁)
      have hd2 := AdaptiveIntervalModel.realIntervalDist_exactMul_le (I₁ := I₁) (I₂ := I₂)
        (J₁ := A₁) (J₂ := A₂)
        (fun _ hz ↦ (RealInterval.abs_le_of_mem hz).trans hI₁)
        (fun _ hz ↦ (RealInterval.abs_le_of_mem hz).trans hA₂)
      have htri := realIntervalDist_triangle (mInt.boxMul u hu0 hu1 I₁ A₁) (I₁.mul A₁) (I₂.mul A₂)
      have h2R : 0 ≤ 2 * Rinv := by positivity
      have hm_le := mul_le_mul_of_nonneg_left hAd h2R
      have hm_le2 := mul_le_mul_of_nonneg_left hI_dist hBAf0
      have hPu_le : P_e * u ≤ P_e * (realIntervalDist T S + u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) (by positivity)
      have hRu_le : B_Af * Rinv * u ≤ B_Af * Rinv * (realIntervalDist T S + u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) (by positivity)
      have h_extra : 0 ≤ 2 * Rinv * (L_Af * (K_Af + 1) * (realIntervalDist T S + u)) := by
        positivity
      have hLe_eq : L_e * (realIntervalDist T S + u) =
          4 * Rinv * (L_Af * (K_Af + 1) * (realIntervalDist T S + u)) +
            B_Af * Rinv * (realIntervalDist T S + u) + P_e * (realIntervalDist T S + u) := by
        dsimp only [L_e]; ring
      refine ⟨h1.trans (by
          dsimp [B_e]
          linarith [mul_nonneg (by positivity : 0 ≤ Rinv) hBAf0,
            show 0 ≤ P_e by positivity]),
        h2.trans (by
          dsimp [B_e]
          linarith [mul_nonneg (by positivity : 0 ≤ Rinv) hBAf0,
            show 0 ≤ P_e by positivity]),
        htri.trans (by linarith)⟩
    have hre := h_mul ((le_max_left _ _).trans (hAf_bd i).1)
      ((le_max_left _ _).trans (hAf_bd i).2.1)
      ((le_max_left _ _).trans (by rw [← complexBoxDist_def]; exact (hAf_bd i).2.2))
    have him := h_mul ((le_max_right _ _).trans (hAf_bd i).1)
      ((le_max_right _ _).trans (hAf_bd i).2.1)
      ((le_max_right _ _).trans (by rw [← complexBoxDist_def]; exact (hAf_bd i).2.2))
    rw [hneg_norm, hneg_norm, hneg_dist]
    refine ⟨?_, ?_, ?_⟩
    · rw [boxVecSmulReal_apply, complexBoxNorm_def, mInt.boxSmulRealInterval_re,
        mInt.boxSmulRealInterval_im]; exact max_le hre.1 him.1
    · rw [complexBoxNorm_def, ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im]
      exact max_le hre.2.1 him.2.1
    · rw [boxVecSmulReal_apply, complexBoxDist_def, mInt.boxSmulRealInterval_re,
        mInt.boxSmulRealInterval_im, ComplexRectInterval.smulReal_re,
        ComplexRectInterval.smulReal_im]; exact max_le hre.2.2 him.2.2
  -- Part 2: paramEvalJacBox vs exactParamEvalJacBox and delta * B
  have hjac_bd : ∀ i j : Fin n,
      complexBoxNorm (paramEvalJacBox F_circ mInt u hu0 hu1 T
        (centeredUnitVecBox mInt u hu0 hu1 x r) i j) ≤ Mdf ∧
      complexBoxNorm (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r) i j) ≤ Mdf ∧
      complexBoxDist (paramEvalJacBox F_circ mInt u hu0 hu1 T
        (centeredUnitVecBox mInt u hu0 hu1 x r) i j)
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r) i j) ≤
          Ldf * (Lc + 1) * (realIntervalDist T S + u) := fun i j ↦ by
    have hj := hjs_bd j hu0 hu1 (hcons_norm hT hc_bd.1) (hcons_norm hS hc_bd.2.1)
    have hMj_le : Mjs j ≤ Mdf :=
      Finset.single_le_sum (f := Mjs) (fun k _ ↦ hMjs0 k) (Finset.mem_univ j)
    have hLj_le : Ljs j ≤ Ldf :=
      Finset.single_le_sum (f := Ljs) (fun k _ ↦ hLjs0 k) (Finset.mem_univ j)
    have h1 := (vecBoxNorm_le_iff (hMjs0 j)).mp hj.1 i
    have h2 := (vecBoxNorm_le_iff (hMjs0 j)).mp hj.2.1 i
    have hcd := hcons_dist (centeredUnitVecBox mInt u hu0 hu1 x r) (exactCenteredUnitVecBox x r)
    have hcd_le : vecBoxDist (Fin.cons (ComplexRectInterval.ofRealInterval T)
        (centeredUnitVecBox mInt u hu0 hu1 x r))
        (Fin.cons (ComplexRectInterval.ofRealInterval S) (exactCenteredUnitVecBox x r)) + u ≤
        (Lc + 1) * (realIntervalDist T S + u) := by
      have h0 : 0 ≤ Lc * realIntervalDist T S := mul_nonneg (by positivity) hTS_nn
      linarith [hc_bd.2.2]
    have hLcu_nn : 0 ≤ (Lc + 1) * (realIntervalDist T S + u) :=
      mul_nonneg (by positivity) (add_nonneg hTS_nn hu0.le)
    have hdist_j : vecBoxDist ((F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1
        (Fin.cons (ComplexRectInterval.ofRealInterval T) (centeredUnitVecBox mInt u hu0 hu1 x r)))
        (exactEvalBox (F_circ.partialCircuit (Fin.succ j))
          (Fin.cons (ComplexRectInterval.ofRealInterval S) (exactCenteredUnitVecBox x r))) ≤
        Ldf * (Lc + 1) * (realIntervalDist T S + u) :=
      hj.2.2.trans ((mul_le_mul_of_nonneg_left hcd_le (hLjs0 j)).trans
        ((mul_le_mul_of_nonneg_right hLj_le hLcu_nn).trans_eq (by ring)))
    have hd_ij := (vecBoxDist_le_iff (mul_nonneg hLdf0 hLcu_nn)).mp
      (hdist_j.trans_eq (by ring)) i
    rw [paramEvalJacBox_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [complexBoxNorm_def]; exact (max_le h1.1 h1.2).trans hMj_le
    · rw [complexBoxNorm_def]; exact (max_le h2.1 h2.2).trans hMj_le
    · rw [complexBoxDist_def]; exact (max_le hd_ij.1 hd_ij.2).trans_eq (by ring)
  have hAdf_term : ∀ i j k : Fin n,
      complexBoxNorm (mInt.boxCMul u hu0 hu1 (singletonMatBox A i k)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r) k j)) ≤
          M_Adf ∧
      complexBoxNorm ((singletonMatBox A i k).mul
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r) k j)) ≤ M_Adf ∧
      complexBoxDist (mInt.boxCMul u hu0 hu1 (singletonMatBox A i k)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r) k j))
        ((singletonMatBox A i k).mul
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r) k j)) ≤
          K_Adf * (realIntervalDist T S + u) := fun i j k ↦ by
    have h1 := hjac_bd k j
    have hd_mul := complexBoxDist_boxCMul_exact_le mInt hu0 hu1 (by positivity) hMdf0
      (hA_n i k) h1.1 (hA_n i k) h1.2.1
    have hselfA : complexBoxDist (singletonMatBox A i k) (singletonMatBox A i k) = 0 := by
      rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
    rw [hselfA, mul_zero, add_zero] at hd_mul
    have hcm_le : (4 * P_Adf + 2 * (RA * Mdf + P_Adf)) * u ≤
        (4 * P_Adf + 2 * (RA * Mdf + P_Adf)) * (realIntervalDist T S + u) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) (by positivity)
    have hm1 := mul_le_mul_of_nonneg_left h1.2.2 (by positivity : 0 ≤ 2 * RA)
    refine ⟨complexBoxNorm_boxCMul_bound mInt hu0 hu1 (by positivity) hMdf0 (hA_n i k) h1.1,
      (complexBoxNorm_exactMul_le' (by positivity) (hA_n i k) h1.2.1).trans
        (by linarith [mul_nonneg (by positivity : 0 ≤ RA) hMdf0,
          show 0 ≤ P_Adf by positivity]),
      hd_mul.trans (by
        have hK_eq : K_Adf * (realIntervalDist T S + u) =
            2 * RA * (Ldf * (Lc + 1) * (realIntervalDist T S + u)) +
              (4 * P_Adf + 2 * (RA * Mdf + P_Adf)) * (realIntervalDist T S + u) := by
          dsimp only [K_Adf]; ring
        linarith)⟩
  have hAdf_bd : ∀ i j : Fin n,
      complexBoxNorm (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r)) i j) ≤
          B_Adf ∧
      complexBoxNorm (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r)) i j) ≤ B_Adf ∧
      complexBoxDist (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r)) i j)
        (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r)) i j) ≤
          L_Adf * (K_Adf + 1) * (realIntervalDist T S + u) := fun i j ↦ by
    have hs := hsum_Adf hu0 hu1 (d := K_Adf * (realIntervalDist T S + u))
      (mul_nonneg (by positivity) (by linarith))
      (fun k ↦ (hAdf_term i j k).1) (fun k ↦ (hAdf_term i j k).2.1)
      (fun k ↦ (hAdf_term i j k).2.2)
    have hK_step : K_Adf * (realIntervalDist T S + u) + u ≤
        (K_Adf + 1) * (realIntervalDist T S + u) := by
      have hring : (K_Adf + 1) * (realIntervalDist T S + u) =
          K_Adf * (realIntervalDist T S + u) + (realIntervalDist T S + u) := by ring
      linarith [hTS_nn]
    have hmul : L_Adf * (K_Adf * (realIntervalDist T S + u) + u) ≤
        L_Adf * ((K_Adf + 1) * (realIntervalDist T S + u)) :=
      mul_le_mul_of_nonneg_left hK_step hLAdf0
    exact ⟨hs.1, hs.2.1, hs.2.2.trans (hmul.trans_eq (by ring))⟩
  let delta_m : Matrix (Fin n) (Fin n) ComplexRectInterval :=
    boxMatSub mInt u hu0 hu1 (idMatBox n)
      (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
        (paramEvalJacBox F_circ mInt u hu0 hu1 T (centeredUnitVecBox mInt u hu0 hu1 x r)))
  let delta_e : Matrix (Fin n) (Fin n) ComplexRectInterval := fun i j ↦
    (idMatBox n i j).sub
      (exactBoxMatMul (singletonMatBox A)
        (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r)) i j)
  have hdel_bd : ∀ i j : Fin n,
      complexBoxNorm (delta_m i j) ≤ B_del ∧
      complexBoxNorm (delta_e i j) ≤ B_del ∧
      complexBoxDist (delta_m i j) (delta_e i j) ≤ L_del * (realIntervalDist T S + u) :=
    fun i j ↦ by
      have hid_n : complexBoxNorm (idMatBox n i j) ≤ M_sub := by
        refine LE.le.trans ?_ (le_max_left 1 B_Adf)
        rw [idMatBox_apply, complexBoxNorm_singleton]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      have hMsub1 : 1 ≤ M_sub := le_max_left _ _
      have h1 := hAdf_bd i j
      have hneg_norm : ∀ Z : ComplexRectInterval, complexBoxNorm Z.neg = complexBoxNorm Z :=
        fun Z ↦ by simp only [complexBoxNorm_def, ComplexRectInterval.neg_re,
          ComplexRectInterval.neg_im, RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo,
          RealInterval.neg_hi, abs_neg, max_comm]
      have hsub_add1 : ∀ Z W : ComplexRectInterval, mInt.boxCSub u hu0 hu1 Z W =
          mInt.boxCAdd u hu0 hu1 Z W.neg := fun Z W ↦ by ext <;> simp [mInt.boxSub_def]
      have hsub_add2 : ∀ Z W : ComplexRectInterval, Z.sub W = Z.add W.neg := fun Z W ↦ by
        ext <;> simp [sub_eq_add_neg]
      have hneg_dist : ∀ Z W : ComplexRectInterval,
          complexBoxDist Z.neg W.neg = complexBoxDist Z W := fun Z W ↦ by
        simp only [complexBoxDist_def, realIntervalDist_def, ComplexRectInterval.neg_re,
          ComplexRectInterval.neg_im, RealInterval.neg_lo, RealInterval.neg_hi, neg_sub_neg,
          abs_sub_comm W.re.lo, abs_sub_comm W.im.lo, abs_sub_comm W.re.hi, abs_sub_comm W.im.hi,
          max_comm]
      dsimp only [delta_m, delta_e]
      rw [boxMatSub_apply, hsub_add1, hsub_add2]
      refine ⟨complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hMsub1 hid_n
          (by rw [hneg_norm]; exact h1.1.trans (le_max_right _ _)),
        (complexBoxNorm_exactAdd_le' hid_n
          (by rw [hneg_norm]; exact h1.2.1.trans (le_max_right _ _))).trans (by linarith), ?_⟩
      have hd := complexBoxDist_boxCAdd_exact_le mInt hu0 hu1 hMsub1
        (Z₂ := idMatBox n i j) (W₂ := (exactBoxMatMul (singletonMatBox A)
          (exactParamEvalJacBox F_circ S (exactCenteredUnitVecBox x r)) i j).neg)
        hid_n (by rw [hneg_norm]; exact h1.1.trans (le_max_right _ _))
      have hself_id : complexBoxDist (idMatBox n i j) (idMatBox n i j) = 0 := by
        rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
      rw [hself_id, zero_add, hneg_dist] at hd
      have hMu : M_sub * u ≤ M_sub * (realIntervalDist T S + u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) (by positivity)
      exact hd.trans (by
        have hd_mul := h1.2.2
        have hL_eq : L_del * (realIntervalDist T S + u) =
            L_Adf * (K_Adf + 1) * (realIntervalDist T S + u) +
              M_sub * (realIntervalDist T S + u) := by
          dsimp only [L_del]; ring
        linarith)
  have hdB_term : ∀ i j : Fin n,
      complexBoxNorm (mInt.boxCMul u hu0 hu1 (delta_m i j) (unitVecBox n j)) ≤ M_delB ∧
      complexBoxNorm ((delta_e i j).mul (unitVecBox n j)) ≤ M_delB ∧
      complexBoxDist (mInt.boxCMul u hu0 hu1 (delta_m i j) (unitVecBox n j))
        ((delta_e i j).mul (unitVecBox n j)) ≤ K_delB * (realIntervalDist T S + u) :=
    fun i j ↦ by
      have h1 := hdel_bd i j
      have hd_mul := complexBoxDist_boxCMul_exact_le mInt hu0 hu1 (by positivity) zero_le_one
        h1.1 (hunitN j) h1.2.1 (hunitN j)
      have hselfU : complexBoxDist (unitVecBox n j) (unitVecBox n j) = 0 := by
        rw [complexBoxDist_def, realIntervalDist_def, realIntervalDist_def]; simp
      rw [hselfU, mul_zero, zero_add, mul_one, mul_one] at hd_mul
      have hcm_le : (4 * P_delB + 2 * (B_del + P_delB)) * u ≤
          (4 * P_delB + 2 * (B_del + P_delB)) * (realIntervalDist T S + u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) (by positivity)
      have hP1 : 1 ≤ P_delB := le_max_left _ _
      have hPB : B_del ≤ P_delB := le_max_right _ _
      refine ⟨(complexBoxNorm_boxCMul_bound mInt hu0 hu1 (by positivity) zero_le_one h1.1
          (hunitN j)).trans (by rw [mul_one]),
        (complexBoxNorm_exactMul_le' (by positivity) h1.2.1 (hunitN j)).trans (by
          rw [mul_one]; dsimp only [M_delB]
          linarith [show (0 : ℝ) ≤ B_del by positivity, hP1]),
        hd_mul.trans (by
          have h1d := h1.2.2
          have hK_eq : K_delB * (realIntervalDist T S + u) =
              2 * L_del * (realIntervalDist T S + u) +
                (4 * P_delB + 2 * (B_del + P_delB)) * (realIntervalDist T S + u) := by
            dsimp only [K_delB]; ring
          linarith)⟩
  have hdB_bd : ∀ i : Fin n,
      complexBoxNorm (mInt.boxMatMulVec u hu0 hu1 delta_m (unitVecBox n) i) ≤ B_dB ∧
      complexBoxNorm (exactBoxMatMulVec delta_e (unitVecBox n) i) ≤ B_dB ∧
      complexBoxDist (mInt.boxMatMulVec u hu0 hu1 delta_m (unitVecBox n) i)
        (exactBoxMatMulVec delta_e (unitVecBox n) i) ≤
          L_dB * (K_delB + 1) * (realIntervalDist T S + u) := fun i ↦ by
    have hs := hsum_dB hu0 hu1 (d := K_delB * (realIntervalDist T S + u))
      (mul_nonneg (by positivity) (by linarith))
      (fun j ↦ (hdB_term i j).1) (fun j ↦ (hdB_term i j).2.1) (fun j ↦ (hdB_term i j).2.2)
    have hK_step : K_delB * (realIntervalDist T S + u) + u ≤
        (K_delB + 1) * (realIntervalDist T S + u) := by
      have hring : (K_delB + 1) * (realIntervalDist T S + u) =
          K_delB * (realIntervalDist T S + u) + (realIntervalDist T S + u) := by ring
      linarith [hTS_nn]
    have hmul : L_dB * (K_delB * (realIntervalDist T S + u) + u) ≤
        L_dB * ((K_delB + 1) * (realIntervalDist T S + u)) :=
      mul_le_mul_of_nonneg_left hK_step hLdB0
    exact ⟨hs.1, hs.2.1, hs.2.2.trans (hmul.trans_eq (by ring))⟩
  -- Part 3: Combine into algoMBox vs exactAlgoMBox
  rw [vecBoxDist_le_iff (mul_nonneg (by positivity) (add_nonneg hTS_nn hu0.le))]
  intro i
  rw [algoMBox_def, exactAlgoMBox_def, mInt.boxVecAdd_apply]
  have he_i := he_bd i
  have hdB_i := hdB_bd i
  have hMtot1 : 1 ≤ M_tot := le_max_left _ _
  have hBe_tot : B_e ≤ M_tot := (le_max_left B_e B_dB).trans (le_max_right 1 _)
  have hBdB_tot : B_dB ≤ M_tot := (le_max_right B_e B_dB).trans (le_max_right 1 _)
  have hadd := complexBoxDist_boxCAdd_exact_le mInt hu0 hu1 hMtot1
    (Z₂ := (ComplexRectInterval.smulReal (RealInterval.singleton r⁻¹)
      (exactBoxMatMulVec (singletonMatBox A)
        (exactParamEvalBox F_circ S (singletonVecBox x)) i)).neg)
    (W₂ := exactBoxMatMulVec delta_e (unitVecBox n) i)
    (he_i.1.trans hBe_tot) (hdB_i.1.trans hBdB_tot)
  have hMu : M_tot * u ≤ M_tot * (realIntervalDist T S + u) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTS_nn) (by positivity)
  have hL_tot : L_tot * (realIntervalDist T S + u) =
      L_e * (realIntervalDist T S + u) + L_dB * (K_delB + 1) * (realIntervalDist T S + u) +
        M_tot * (realIntervalDist T S + u) := by dsimp only [L_tot]; ring
  have htot : complexBoxDist _ _ ≤ L_tot * (realIntervalDist T S + u) :=
    hadd.trans (by linarith [he_i.2.2, hdB_i.2.2])
  rw [complexBoxDist_def] at htot
  exact ⟨(le_max_left _ _).trans htot, (le_max_right _ _).trans htot⟩

end UniformAlgoMBoxConvergence

end

end Papers.arxiv_2401_17973
