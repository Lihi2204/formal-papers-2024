module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.FrankWolfe

/-!
# Zero-Gradient Optimum Branch of the Frank–Wolfe Finite QCQP

Formalization of the `g_★ = 0` (`∇f(x_★) = 0`) branch of the Frank–Wolfe Performance Estimation
Problem (`Eqn:OptFWInfinite` and `Eqn:OptFWFinite` in `FrankWolfe.tex`, lines 31–32 and 53):

1. **Two-branch decomposition (`FrankWolfe.tex:31-32`)**: defines `pFWInfiniteZeroGrad` (the
   `∇φ(x_★) = 0` branch of `Eqn:OptFWInfinite`) and proves
   `pFWInfinite_eq_max_ext_zeroGrad`: `pFWInfinite = max pFWInfiniteExt pFWInfiniteZeroGrad`.
2. **Zero-gradient finite QCQP (`FrankWolfe.tex:53`)**: defines `FWZeroGradQCQPVars`,
   `IsFWZeroGradQCQPFeasible` (removing `n_★` and its normal-cone constraints while retaining
   `x_★, g_★ = 0, f_★, w_★` in `K_★`), and `pFWZeroGradQCQP`.
3. **Exact PEP equivalence & combined split**: proves `zero_le_pFWInfiniteZeroGrad`,
   `zero_le_pFWZeroGradQCQP`, `pFWInfiniteZeroGrad_eq_pFWZeroGradQCQP`, and the full two-branch
   reformulation `pFWInfinite_eq_max_qcqp` (`pFWInfinite = max pFWQCQP pFWZeroGradQCQP`).

## Formalization Notes

None in this module.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Gradient Matrix BigOperators Topology

namespace Papers.arxiv_2410_14811

section ZeroGradBranch

/-- Interior/zero-gradient optimum branch (`∇φ(x_★) = 0`) of `Eqn:OptFWInfinite`
(`FrankWolfe.tex`, lines 31–32 and 53). -/
@[expose] noncomputable def pFWInfiniteZeroGrad (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (N : ℕ) (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞) :
    EReal :=
  sSup {v : EReal | ∃ (φ : E → EReal) (C : Set E) (x₀ xStar : E) (z : Fin N → E),
    IsFWInfiniteInstance h μ L α β D φ C x₀ xStar z ∧
    ∇ (fun w ↦ (φ w).toReal) xStar = 0 ∧ v = ((fwMinGap φ x₀ xStar h z : ℝ) : EReal)}

/-- Definitional unfolding of `pFWInfiniteZeroGrad`. -/
theorem pFWInfiniteZeroGrad_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞) :
    pFWInfiniteZeroGrad E N h μ L α β D =
      sSup {v : EReal | ∃ (φ : E → EReal) (C : Set E) (x₀ xStar : E) (z : Fin N → E),
        IsFWInfiniteInstance h μ L α β D φ C x₀ xStar z ∧
        ∇ (fun w ↦ (φ w).toReal) xStar = 0 ∧ v = ((fwMinGap φ x₀ xStar h z : ℝ) : EReal)} := by
  rfl

/-- **Infinite-dimensional two-branch split (`FrankWolfe.tex:31-32`)**:
solving `Eqn:OptFWInfinite` without assumptions on `∇φ(x_★)` equals the maximum of the exterior
(`∇φ(x_★) ≠ 0`) branch `pFWInfiniteExt` and the zero-gradient (`∇φ(x_★) = 0`) branch
`pFWInfiniteZeroGrad`. -/
theorem pFWInfinite_eq_max_ext_zeroGrad (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (N : ℕ) (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞) :
    pFWInfinite E N h μ L α β D =
      max (pFWInfiniteExt E N h μ L α β D) (pFWInfiniteZeroGrad E N h μ L α β D) := by
  refine le_antisymm (sSup_le ?_) (max_le (sSup_le ?_) (sSup_le ?_))
  · rintro _ ⟨φ, C, x₀, xStar, z, hI, rfl⟩
    by_cases hg : ∇ (fun w ↦ (φ w).toReal) xStar = 0
    · exact le_max_of_le_right (le_sSup ⟨φ, C, x₀, xStar, z, hI, hg, rfl⟩)
    · exact le_max_of_le_left (le_sSup ⟨φ, C, x₀, xStar, z, hI, hg, rfl⟩)
  · rintro _ ⟨φ, C, x₀, xStar, z, hI, -, rfl⟩
    exact le_sSup ⟨φ, C, x₀, xStar, z, hI, rfl⟩
  · rintro _ ⟨φ, C, x₀, xStar, z, hI, -, rfl⟩
    exact le_sSup ⟨φ, C, x₀, xStar, z, hI, rfl⟩

/-- Non-vacuity and nonnegativity of `pFWInfiniteZeroGrad`: for `0 < L`, `0 < β`, and `2 / β ≤ D`,
an `F_{0, L}`-interpolant at `(0, 0, 0)` on `closedBall 0 (1 / β)` gives
`(0 : EReal) ≤ pFWInfiniteZeroGrad`. -/
theorem zero_le_pFWInfiniteZeroGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (h : Fin N → ℝ) {L β D : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hD : 2 / β ≤ D) :
    (0 : EReal) ≤
      pFWInfiniteZeroGrad E N h 0 (ENNReal.ofReal L) 0 (ENNReal.ofReal β) (ENNReal.ofReal D) := by
  have hFunc : IsFuncInterpolable (E := E) 0 (ENNReal.ofReal L)
      (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) :=
    (funcInterp_zero_lt_iff hL).2 fun _ _ ↦ by simp
  rw [isFuncInterpolable_iff] at hFunc
  obtain ⟨φ, hφ_in, hφ_match⟩ := hFunc
  obtain ⟨_, _, _, _, hsub⟩ := inFuncClass_real_regularity ENNReal.ofReal_ne_top hφ_in
  have hgStar : ∇ (fun w ↦ (φ w).toReal) 0 = 0 := (hsub 0 0).1 (hφ_match ()).2
  let r : ℝ := 1 / β
  let C : Set E := Metric.closedBall (0 : E) r
  have hr_pos : 0 < r := one_div_pos.2 hβ
  have hC_in : InSetClass 0 (ENNReal.ofReal β) (ENNReal.ofReal D) C := by
    have hr_inv : (ENNReal.ofReal β)⁻¹ = ENNReal.ofReal r := by
      simp [r, ENNReal.ofReal_inv_of_pos hβ]
    rw [inSetClass_iff]
    refine ⟨isStronglyConvexSet_zero_iff.2 ⟨⟨0, Metric.mem_closedBall_self hr_pos.le⟩,
        isClosed_closedBall, convex_closedBall 0 r⟩, ?_, Or.inr ⟨isBounded_closedBall, ?_⟩⟩
    · rw [isSmoothSet_def]
      refine ⟨⟨0, Metric.mem_closedBall_self hr_pos.le⟩, isClosed_closedBall,
        convex_closedBall 0 r, fun s hs0 hs_le z hz n hn hn1 y hy ↦ ?_⟩
      rw [hr_inv] at hs_le
      have hs_r : s ≤ r := by
        have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).2 hs_le
        simpa [ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal hr_pos.le] using htr
      have hz_norm : ‖z‖ = r := by
        have hclC : IsClosed C := isClosed_closedBall
        have hmem : z ∈ C := hclC.closure_eq ▸ hz.1
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        refine le_antisymm hmem ?_
        by_contra hlt; push Not at hlt
        exact hz.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
      have hn_eq : n = (1 / r) • z := by
        have hlin : ⟪z, n⟫_ℝ = r := by
          have hball_le : ∀ u ∈ C, ⟪n, u - z⟫_ℝ ≤ 0 := hn.2
          have hcs : ⟪z, n⟫_ℝ ≤ r := by
            calc ⟪z, n⟫_ℝ ≤ ‖z‖ * ‖n‖ := real_inner_le_norm z n
              _ = r := by rw [hz_norm, hn1, mul_one]
          by_contra hne
          have hlt : ⟪z, n⟫_ℝ < r := lt_of_le_of_ne hcs hne
          have hz_proj : (r • n) ∈ C := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg hr_pos.le, hn1, mul_one]
          have hp := hball_le (r • n) hz_proj
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1,
            real_inner_comm] at hp
          linarith
        have hsq : ‖n - (1 / r) • z‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hn1, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hr_pos.le),
            hz_norm, real_inner_smul_right, real_inner_comm z n, hlin]
          field_simp [hr_pos.ne']; ring
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      have hhy : ‖y - (1 - s / r) • z‖ ≤ s := by
        rw [hn_eq, smul_smul, mul_one_div] at hy
        simpa only [show y - (z - (s / r) • z) = y - (1 - s / r) • z by module] using hy
      calc ‖y - 0‖ = ‖(y - (1 - s / r) • z) + (1 - s / r) • z‖ := by rw [sub_zero, sub_add_cancel]
        _ ≤ ‖y - (1 - s / r) • z‖ + ‖(1 - s / r) • z‖ := norm_add_le _ _
        _ ≤ s + |1 - s / r| * r := by
            refine add_le_add hhy ?_
            rw [norm_smul, Real.norm_eq_abs, hz_norm]
        _ = r := by
            have hdiv : s / r ≤ 1 := (div_le_one hr_pos).2 hs_r
            rw [abs_of_nonneg (sub_nonneg.2 hdiv)]
            field_simp [hr_pos.ne']; ring
    · calc Metric.diam C ≤ 2 * r := Metric.diam_closedBall hr_pos.le
        _ = 2 / β := by simp [r, div_eq_mul_inv]
        _ ≤ D := hD
        _ = (ENNReal.ofReal D).toReal := (ENNReal.toReal_ofReal (le_trans (by positivity) hD)).symm
  have hiter0 : ∀ k : Fin (N + 1), fwIterates (0 : E) h 0 k = 0 := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih => simp [ih]
  have hInst : IsFWInfiniteInstance h 0 (ENNReal.ofReal L) 0 (ENNReal.ofReal β)
      (ENNReal.ofReal D) φ C 0 0 0 := by
    refine ⟨hφ_in, hC_in, Metric.mem_closedBall_self hr_pos.le,
      Metric.mem_closedBall_self hr_pos.le,
      (neg_grad_mem_normalCone_iff_isMinOn ENNReal.ofReal_ne_top hφ_in
        (convex_closedBall 0 r) (Metric.mem_closedBall_self hr_pos.le)).1
        ⟨Metric.mem_closedBall_self hr_pos.le, fun y _ ↦ by simp [hgStar]⟩,
      fun i ↦ ⟨Metric.mem_closedBall_self hr_pos.le, isMinOn_iff.2 fun y _ ↦ by
        simp [hiter0 i.castSucc, hgStar]⟩⟩
  have hgap : fwMinGap φ 0 0 h 0 = 0 := by
    rw [fwMinGap_def]
    have heq : (fun k : Fin (N + 1) ↦ (φ (fwIterates 0 h 0 k)).toReal - (φ 0).toReal) =
        fun _ ↦ 0 := funext fun k ↦ by simp [hiter0 k]
    rw [heq]; exact Finset.inf'_const _ _
  exact le_sSup ⟨φ, C, 0, 0, 0, hInst, hgStar, by rw [hgap, EReal.coe_zero]⟩

/-- Decision variables `(x_k, g_k, f_k, f_min, w_k, z_i, n_i)` of the `g_★ = 0` branch of the
finite-dimensional Frank–Wolfe QCQP (`Eqn:OptFWFinite` in `FrankWolfe.tex:53`), omitting `n_★`. -/
structure FWZeroGradQCQPVars (E : Type*) (N : ℕ) where
  /-- Extended iterate points `x_★` (`none`) and `x_0, ..., x_N` (`some k`). -/
  x : Option (Fin (N + 1)) → E
  /-- Extended gradient vectors `g_★` (`none`) and `g_0, ..., g_N` (`some k`). -/
  g : Option (Fin (N + 1)) → E
  /-- Extended function values `f_★` (`none`) and `f_0, ..., f_N` (`some k`). -/
  f : Option (Fin (N + 1)) → ℝ
  /-- Lower-bound objective variable `f_min`. -/
  fMin : ℝ
  /-- Auxiliary center points `w_★` (`none`) and `w_0, ..., w_N` (`some k`). -/
  w : Option (Fin (N + 1)) → E
  /-- Linear minimization oracle points `z_0, ..., z_{N-1}`. -/
  z : Fin N → E
  /-- Outward unit normal vectors `n_0, ..., n_{N-1}` (`n_★` removed as `g_★ = 0`). -/
  n : Fin N → E

/-- Feasibility predicate of the `g_★ = 0` finite-dimensional Frank–Wolfe QCQP
(`Eqn:OptFWFinite`, `FrankWolfe.tex:36-53`) for `μ = 0, α = 0`: `g_★ = 0`, `n_★` and its
constraints are omitted (`I = Fin N`), while `x_★, g_★, f_★, w_★` remain in `K_★`. -/
@[expose] def IsFWZeroGradQCQPFeasible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ)
    (V : FWZeroGradQCQPVars E N) : Prop :=
  V.g none = 0 ∧
  (∀ k : Fin (N + 1), V.fMin - V.f (some k) ≤ 0) ∧
  (∀ k l : Option (Fin (N + 1)),
    V.f k - V.f l + ⟪V.g k, V.x l - V.x k⟫_ℝ + (1 / (2 * L)) * ‖V.g k - V.g l‖ ^ 2 ≤ 0) ∧
  (∀ i : Fin N, V.x (some i.succ) = (1 - h i) • V.x (some i.castSucc) + h i • V.z i) ∧
  (∀ i j : Fin N,
    ⟪-V.g (some i.castSucc), (V.z j - (1 / β) • V.n j) - (V.z i - (1 / β) • V.n i)⟫_ℝ ≤ 0) ∧
  (∀ (i : Fin N) (k : Option (Fin (N + 1))),
    ⟪-V.g (some i.castSucc), V.w k - (V.z i - (1 / β) • V.n i)⟫_ℝ ≤ 0) ∧
  (∀ k : Option (Fin (N + 1)), ‖V.x k - V.w k‖ ^ 2 ≤ (1 / β) ^ 2) ∧
  (∀ i j : Fin N,
    ‖(V.z i - (1 / β) • V.n i) - (V.z j - (1 / β) • V.n j)‖ ^ 2 ≤ (D - 2 / β) ^ 2) ∧
  (∀ (i : Fin N) (k : Option (Fin (N + 1))),
    ‖(V.z i - (1 / β) • V.n i) - V.w k‖ ^ 2 ≤ (D - 2 / β) ^ 2) ∧
  (∀ k l : Option (Fin (N + 1)), ‖V.w k - V.w l‖ ^ 2 ≤ (D - 2 / β) ^ 2) ∧
  (∀ i : Fin N, ⟪V.g (some i.castSucc), V.n i⟫_ℝ ≤ 0) ∧
  (∀ i : Fin N, ‖V.n i‖ ^ 2 = 1) ∧
  (∀ i : Fin N, ⟪V.g (some i.castSucc), V.n i⟫_ℝ ^ 2 = ‖V.g (some i.castSucc)‖ ^ 2)

/-- Optimal value `p_{FW, g_★=0}(N; θ) ∈ EReal` of the `g_★ = 0` finite-dimensional QCQP
(`Eqn:OptFWFinite`, `FrankWolfe.tex:53`). -/
@[expose] noncomputable def pFWZeroGradQCQP (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) : EReal :=
  sSup {v : EReal | ∃ V : FWZeroGradQCQPVars E N,
    IsFWZeroGradQCQPFeasible h L β D V ∧ v = ((V.fMin - V.f none : ℝ) : EReal)}

/-- Non-vacuity and nonnegativity of `pFWZeroGradQCQP`: in any nontrivial inner product space `E`,
for arbitrary `N, h, L, β, D` (even `D = 2 / β`), `IsFWZeroGradQCQPFeasible` is
inhabited with objective `0`, so `(0 : EReal) ≤ pFWZeroGradQCQP E N h L β D`. -/
theorem zero_le_pFWZeroGradQCQP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) :
    (0 : EReal) ≤ pFWZeroGradQCQP E N h L β D := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e₀ : E := unitVec u
  have he₀ : ‖e₀‖ = 1 := norm_unitVec hu
  let V : FWZeroGradQCQPVars E N :=
    { x := fun k ↦ match k with | none => 0 | some _ => (1 / β) • e₀
      g := fun _ ↦ 0
      f := fun _ ↦ 0
      fMin := 0
      w := fun _ ↦ 0
      z := fun _ ↦ (1 / β) • e₀
      n := fun _ ↦ e₀ }
  have hFeas : IsFWZeroGradQCQPFeasible h L β D V := by
    refine ⟨rfl, fun _ ↦ by simp [V], fun _ _ ↦ by simp [V], fun i ↦ ?_,
      fun _ _ ↦ by simp [V], fun _ _ ↦ by simp [V], fun k ↦ ?_,
      fun _ _ ↦ by simp [V, sq_nonneg], fun _ _ ↦ by simp [V, sq_nonneg],
      fun _ _ ↦ by simp [V, sq_nonneg], fun _ ↦ by simp [V], fun _ ↦ by simp [V, he₀],
      fun _ ↦ by simp [V]⟩
    · dsimp only [V]
      rw [← add_smul, sub_add_cancel, one_smul]
    · cases k with
      | none => simp [V, sq_nonneg]
      | some m =>
        dsimp only [V]
        rw [sub_zero, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
  exact le_sSup ⟨V, hFeas, by simp [V]⟩

/-- **Exact `g_★ = 0` PEP equivalence (`Eqn:OptFWInfinite` vs `Eqn:OptFWFinite`,
`FrankWolfe.tex:53`)**:
for smooth convex functions (`μ = 0, 0 < L < ∞`) over `β`-smooth convex sets (`α = 0, 0 < β < ∞`,
`2 / β ≤ D`) with `h_i ∈ [0, 1]`, the `g_★ = 0` infinite-dimensional PEP value equals
`pFWZeroGradQCQP`. -/
theorem pFWInfiniteZeroGrad_eq_pFWZeroGradQCQP {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {N : ℕ} {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    {L β D : ℝ} (hL : 0 < L) (hβ : 0 < β) (hD : 2 / β ≤ D) :
    pFWInfiniteZeroGrad E N h 0 (ENNReal.ofReal L) 0 (ENNReal.ofReal β) (ENNReal.ofReal D) =
      pFWZeroGradQCQP E N h L β D := by
  set L' := ENNReal.ofReal L; set β' := ENNReal.ofReal β; set D' := ENNReal.ofReal D
  have hLt : L' ≠ ⊤ := ENNReal.ofReal_ne_top; have hβ0 : β' ≠ 0 := (ENNReal.ofReal_pos.2 hβ).ne'
  have hDt : D' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD_toReal : D'.toReal = D := ENNReal.toReal_ofReal (le_trans (by positivity) hD)
  have hrSm : β'⁻¹.toReal = 1 / β := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hβ.le, one_div]
  have h2div : 2 * (1 / β) = 2 / β := by ring
  have hD_ge : D' = ⊤ ∨ 2 * β'⁻¹.toReal ≤ D'.toReal :=
    Or.inr (by rw [hrSm, hD_toReal, h2div]; exact hD)
  have hslack0 : interpSlack β' 0 = 0 := by
    rw [interpSlack_def, hrSm]; exact max_eq_left (by linarith [show 0 ≤ 1 / β by positivity])
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨φ, C, x₀, xStar, z, hI, hgStar, rfl⟩
    have hI' := hI; rcases hI' with ⟨hφ, hC, hx₀, hxStar, _, horacle⟩
    obtain ⟨hcoe, hcv, hLip, _, _⟩ := inFuncClass_real_regularity hLt hφ
    set x := fwPointsExt x₀ xStar h z; set g := fun k ↦ ∇ (fun w ↦ (φ w).toReal) (x k)
    set fVal := fun k ↦ (φ (x k)).toReal
    by_cases hzero : ∃ i : Fin N, g (some i.castSucc) = 0
    · obtain ⟨i, hi0⟩ := hzero
      have hsupp := hcv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt (x (some i.castSucc))) xStar
      change fVal (some i.castSucc) + ⟪g (some i.castSucc), xStar - x (some i.castSucc)⟫_ℝ ≤
        fVal none at hsupp
      rw [hi0, inner_zero_left, add_zero] at hsupp
      have hgap_le : fwMinGap φ x₀ xStar h z ≤ 0 := by
        have hle := Finset.inf'_le (fun m : Fin (N + 1) ↦
          (φ (fwIterates x₀ h z m)).toReal - (φ xStar).toReal) (Finset.mem_univ i.castSucc)
        change fwMinGap φ x₀ xStar h z ≤ fVal (some i.castSucc) - fVal none at hle
        linarith
      exact (EReal.coe_le_coe_iff.2 hgap_le).trans
        (by simpa only [EReal.coe_zero] using zero_le_pFWZeroGradQCQP N h L β D)
    · push Not at hzero
      have hg_ne : ∀ i : Fin N, -g (some i.castSucc) ≠ 0 := fun i ↦ neg_ne_zero.2 (hzero i)
      obtain ⟨_, hFunc⟩ :=
        (fw_interpol_ext_iff hLt x₀ xStar h z g fVal).1 ⟨φ, C, ⟨hI, fun k ↦ ⟨hcoe (x k), rfl⟩⟩⟩
      have hFuncIneq := (funcInterp_zero_lt_iff hL).1 hFunc
      have hC_cv : Convex ℝ C := by
        rw [inSetClass_iff, isStronglyConvexSet_def] at hC; exact hC.1.2.2.1
      have hSetFull : IsSetInterpolable 0 β' D' z (fun i ↦ -g (some i.castSucc))
          x (fun _ ↦ 0) := by
        rw [isSetInterpolable_iff]; refine ⟨C, hC, fun i ↦ ?_, fun k ↦ by
          simpa [deltaInterior_zero] using match k with
            | none => hxStar
            | some m => fwIterates_mem_of_convex hC_cv hx₀ hh
              (fun j ↦ (horacle j).1) m⟩
        exact ⟨(horacle i).1, neg_mem_normalCone_iff_isMinOn_inner.2 (horacle i)⟩
      obtain ⟨w, hS1, hS2, hS3, hS456⟩ :=
        (cor_interp_smooth hβ0 hg_ne (fun _ ↦ le_rfl) hD_ge).1 hSetFull
      rcases hS456 with hD_top | ⟨hS4, hS5, hS6⟩; · exact absurd hD_top hDt
      let n : Fin N → E := fun i ↦ unitVec (-g (some i.castSucc))
      have hng : ∀ i : Fin N, -g (some i.castSucc) = ‖g (some i.castSucc)‖ • n i := fun i ↦ by
        dsimp only [n]
        rw [unitVec_def, norm_neg, smul_inv_smul₀ (norm_pos_iff.2 (hzero i)).ne']
      let V : FWZeroGradQCQPVars E N :=
        ⟨x, g, fVal, fwMinGap φ x₀ xStar h z + fVal none, w, z, n⟩
      refine le_sSup ⟨V, ?_, by dsimp only [V]; ring_nf⟩
      refine ⟨by simpa [V, g, x] using hgStar, fun k ↦ ?_,
        fun k l ↦ by linarith [hFuncIneq k l], fun _ ↦ rfl,
        fun i j ↦ ?_, fun i k ↦ ?_, fun k ↦ ?_, fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_,
        fun i ↦ ((unitNormal_constraints_iff (hzero i)).2 rfl).1,
        fun i ↦ ((unitNormal_constraints_iff (hzero i)).2 rfl).2.1,
        fun i ↦ ((unitNormal_constraints_iff (hzero i)).2 rfl).2.2⟩
      · have hle := Finset.inf'_le (fun m : Fin (N + 1) ↦
          (φ (fwIterates x₀ h z m)).toReal - (φ xStar).toReal) (Finset.mem_univ k)
        change fwMinGap φ x₀ xStar h z ≤ fVal (some k) - fVal none at hle; linarith
      · rw [hng i, real_inner_smul_left]; have h1 := hS1 i j; rw [hrSm] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h1
      · rw [hng i, real_inner_smul_left]; have h2 := hS2 i k
        rw [hrSm, hslack0, zero_smul, add_zero] at h2
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h2
      · exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hrSm, hslack0] using hS3 k) 2
      · have h4 := hS4 i j; rw [hrSm, hD_toReal, h2div] at h4
        exact pow_le_pow_left₀ (norm_nonneg _) h4 2
      · have h5 := hS5 i k; rw [hrSm, hD_toReal, hslack0, sub_zero, h2div] at h5
        exact pow_le_pow_left₀ (norm_nonneg _) h5 2
      · have h6 := hS6 k l; rw [hrSm, hD_toReal, hslack0, sub_zero, sub_zero, h2div] at h6
        exact pow_le_pow_left₀ (norm_nonneg _) h6 2
  · rintro _ ⟨V, hFeas, rfl⟩
    rcases hFeas with
      ⟨hgStar, hfMin, hFunc, hStep, hN1, hN2, hDistXW, hD4, hD5, hD6, hGN, hNUnit, hGNSq⟩
    by_cases hzero : ∃ i : Fin N, V.g (some i.castSucc) = 0
    · obtain ⟨i, hi0⟩ := hzero
      have hfn := hFunc (some i.castSucc) none
      rw [hi0, hgStar, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        inner_zero_left, add_zero, add_zero] at hfn
      have hgap_le : V.fMin - V.f none ≤ 0 := by linarith [hfMin i.castSucc]
      exact (EReal.coe_le_coe_iff.2 hgap_le).trans
        (zero_le_pFWInfiniteZeroGrad N h hL hβ hD)
    · push Not at hzero
      have hg_ne : ∀ i : Fin N, -V.g (some i.castSucc) ≠ 0 := fun i ↦ neg_ne_zero.2 (hzero i)
      have hx_eq : V.x = fwPointsExt (V.x (some 0)) (V.x none) h V.z := by
        ext k; cases k with | none => rfl | some m =>
          simp only [fwPointsExt_some]; induction m using Fin.induction with
          | zero => simp | succ i ih => rw [hStep i, ih, fwIterates_succ]
      have hn_eq : ∀ i : Fin N, V.n i = unitVec (-V.g (some i.castSucc)) := fun i ↦
        (unitNormal_constraints_iff (hzero i)).1 ⟨hGN i, hNUnit i, hGNSq i⟩
      have hSetFull : IsSetInterpolable 0 β' D' V.z (fun i ↦ -V.g (some i.castSucc))
          V.x (fun _ ↦ 0) := by
        refine (cor_interp_smooth hβ0 hg_ne (fun _ ↦ le_rfl) hD_ge).2 ⟨V.w, ?_, ?_, ?_, Or.inr ?_⟩
        · intro i j; have h1 := hN1 i j
          rw [(neg_eq_norm_smul_of_unitNormal_constraints (hGN i) (hNUnit i) (hGNSq i)).1,
            real_inner_smul_left] at h1
          simpa only [hrSm, ← hn_eq] using
            nonpos_of_mul_nonpos_right h1 (norm_pos_iff.2 (hzero i))
        · intro i k; have h2 := hN2 i k
          rw [(neg_eq_norm_smul_of_unitNormal_constraints (hGN i) (hNUnit i) (hGNSq i)).1,
            real_inner_smul_left] at h2
          simpa only [hrSm, hslack0, zero_smul, add_zero, ← hn_eq] using
            nonpos_of_mul_nonpos_right h2 (norm_pos_iff.2 (hzero i))
        · intro k; rw [hrSm, hslack0, sub_zero, add_zero]
          nlinarith [hDistXW k, norm_nonneg (V.x k - V.w k), show (0 : ℝ) ≤ 1 / β by positivity]
        · have hD0 : 0 ≤ D - 2 / β := by linarith
          refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_⟩
          · rw [hrSm, hD_toReal, ← hn_eq i, ← hn_eq j, h2div]
            nlinarith [hD4 i j,
              norm_nonneg ((V.z i - (1 / β) • V.n i) - (V.z j - (1 / β) • V.n j))]
          · rw [hrSm, hD_toReal, hslack0, sub_zero, ← hn_eq i, h2div]
            nlinarith [hD5 i k, norm_nonneg ((V.z i - (1 / β) • V.n i) - V.w k)]
          · rw [hrSm, hD_toReal, hslack0, sub_zero, sub_zero, h2div]
            nlinarith [hD6 k l, norm_nonneg (V.w k - V.w l)]
      have hFuncInt : IsFuncInterpolable 0 L'
          (fwPointsExt (V.x (some 0)) (V.x none) h V.z) V.g V.f := by
        rw [← hx_eq, funcInterp_zero_lt_iff hL]; intro k l; linarith [hFunc k l]
      rw [isSetInterpolable_iff] at hSetFull; rw [isFuncInterpolable_iff] at hFuncInt
      rcases hSetFull with ⟨C, hC, hzv, hx_int⟩; rcases hFuncInt with ⟨φ, hφ, hmatch⟩
      obtain ⟨_, _, _, _, hsub⟩ := inFuncClass_real_regularity hLt hφ
      have hgrad : ∀ k, ∇ (fun w ↦ (φ w).toReal) (fwPointsExt (V.x (some 0)) (V.x none) h V.z k) =
          V.g k := fun k ↦ (hsub _ _).1 (hmatch k).2
      have hgStar_φ : ∇ (fun w ↦ (φ w).toReal) (V.x none) = 0 := by
        simpa [fwPointsExt_none, hgStar] using hgrad none
      have hx0_C : V.x (some 0) ∈ C := by simpa [deltaInterior_zero] using hx_int (some 0)
      have hxStar_C : V.x none ∈ C := by simpa [deltaInterior_zero] using hx_int none
      have hC_cv : Convex ℝ C := by
        rw [inSetClass_iff, isStronglyConvexSet_def] at hC; exact hC.1.2.2.1
      have hminStar : IsMinOn φ C (V.x none) :=
        (neg_grad_mem_normalCone_iff_isMinOn hLt hφ hC_cv hxStar_C).1
          (by rw [hgStar_φ, neg_zero]; exact ⟨hxStar_C, fun y _ ↦ by simp⟩)
      have horacle : ∀ i : Fin N, V.z i ∈ C ∧
          IsMinOn (fun y ↦ ⟪∇ (fun w ↦ (φ w).toReal)
            (fwIterates (V.x (some 0)) h V.z i.castSucc), y⟫_ℝ) C (V.z i) := fun i ↦ by
        have hi := hzv i
        rw [← hgrad (some i.castSucc), fwPointsExt_some] at hi
        exact neg_mem_normalCone_iff_isMinOn_inner.1 hi.2
      have hInst : IsFWInfiniteInstance h 0 L' 0 β' D' φ C (V.x (some 0)) (V.x none) V.z :=
        ⟨hφ, hC, hx0_C, hxStar_C, hminStar, horacle⟩
      have hgap_ge : V.fMin - V.f none ≤ fwMinGap φ (V.x (some 0)) (V.x none) h V.z := by
        rw [fwMinGap_def, Finset.le_inf'_iff]; intro k _
        have hfk := congrArg EReal.toReal (hmatch (some k)).1
        have hf0 := congrArg EReal.toReal (hmatch none).1
        simp only [fwPointsExt_some, fwPointsExt_none, EReal.toReal_coe] at hfk hf0
        rw [hfk, hf0]; linarith [hfMin k]
      exact (EReal.coe_le_coe_iff.2 hgap_ge).trans
        (le_sSup ⟨φ, C, V.x (some 0), V.x none, V.z, hInst, hgStar_φ, rfl⟩)

/-- **Full two-branch QCQP reformulation of `Eqn:OptFWInfinite` (`FrankWolfe.tex:31-32, 53`)**:
for smooth convex functions (`μ = 0, 0 < L < ∞`) over `β`-smooth convex sets (`α = 0, 0 < β < ∞`,
`2 / β ≤ D`) with `h_i ∈ [0, 1]`,
`pFWInfinite = max pFWQCQP pFWZeroGradQCQP`. -/
theorem pFWInfinite_eq_max_qcqp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {N : ℕ} {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    {L β D : ℝ} (hL : 0 < L) (hβ : 0 < β) (hD : 2 / β ≤ D) :
    pFWInfinite E N h 0 (ENNReal.ofReal L) 0 (ENNReal.ofReal β) (ENNReal.ofReal D) =
      max (pFWQCQP E N h L β D) (pFWZeroGradQCQP E N h L β D) := by
  rw [pFWInfinite_eq_max_ext_zeroGrad, pFWInfiniteExt_eq_pFWQCQP hh hL hβ hD,
    pFWInfiniteZeroGrad_eq_pFWZeroGradQCQP hh hL hβ hD]

end ZeroGradBranch

end Papers.arxiv_2410_14811
