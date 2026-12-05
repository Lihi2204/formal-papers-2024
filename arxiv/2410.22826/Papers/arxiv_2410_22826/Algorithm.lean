module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Schöbi, Nicolas Lanzetti, Florian
   Dörfler, Raffaello D'Andrea, Antonio Terpin, "Distributionally Robust Linear Quadratic
   Gaussian Regulator with Stationary Distributions", arXiv:2410.22826,
   https://arxiv.org/abs/2410.22826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22826.NashEquilibrium

/-!
# Regularized Iterated Best Response Algorithm (Algorithm 1)

Formalization of Section III.A (`algo.tex`, `standalone.tex`) and the best-response invariance
properties of Section III.B (`technicalities.tex`) of `arXiv:2410.22826`:

1. **Engineer's Turn (`standalone.tex:26-30`, `algo.tex:27-33`)**: `engineerTurn` computes the
   unique optimal purified-output feedback gain $K^{\mathrm{min}} \in \mathcal{K}' \subseteq
   \mathcal{K}$ minimizing $\mathcal{J}_{\mathrm{lin}}(\cdot, \Sigma)$ for any $\Sigma \in
   \mathcal{G}'$, leaving the minimization unchanged across $\mathcal{K}'$, $\mathcal{K}''$, and
   $\mathcal{K}$ (`engineerTurn_spec`).
2. **Devil's Turn (`standalone.tex:32-67`, `algo.tex:45-52`)**: `devilComponentTurn` implements the
   exact closed-form Gelbrich trace maximizer $\gamma_z^2 (\gamma_z I - P_z)^{-1}
   \widehat{\Sigma}_z (\gamma_z I - P_z)^{-1}$ with unique bisection dual variable $\gamma_z >
   \lambda_{\max}(P_z)$ solving $\mathrm{tr}(\widehat{\Sigma}_z P_z^2 (\gamma_z I - P_z)^{-2}) =
   r_z^2$ when $P_z \neq 0$, and sets $\Sigma_z^{\mathrm{max}} \gets \widehat{\Sigma}_z$ when
   $P_z = 0$; `devilTurn` assembles the separable covariance update, lying in $\mathcal{G}'$ and
   maximizing $\mathcal{J}_{\mathrm{lin}}(K, \cdot)$ over both $\mathcal{G}$ and $\mathcal{G}'$.
3. **Regularized IBR (`algo:regularized-ibr`)**: relational trajectory specification
   `IsRegularizedIBRTraj` (supporting arbitrary best-response tie-breaking and the delay switch
   $\delta \in \{0, 1\}$ via `δ : Bool`) and deterministic executable recursion
   `regularizedIBRIterate` initialized at $(K^{(0)}, \Sigma^{(0)}) = (0, \widehat{\Sigma})$,
   together with domain invariance and best-response realization proofs.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

noncomputable section

open Filter GameTheory Matrix MeasureTheory Optimization ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise MatrixOrder NNReal

namespace Papers.arxiv_2410_22826

/-! ### 1. Engineer's Turn and Devil's Turn Best-Response Operators -/

section BestResponseTurns

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- **Engineer's turn (`algo.tex:28-33`, `standalone.tex:26-30`)**: unique optimal purified-output
feedback gain minimizing `drlqgLinearCost sys · sig` over `causalGainSet T m p`. -/
def engineerTurn (sys : DRLQGSystem T n m p)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    Matrix (Fin T × m) (Fin T × p) ℝ :=
  purifiedBestGain sys.P sys.Q sys.R sys.A sys.B sys.C sig

/-- Optimality, uniqueness, and reduced-set invariance of `engineerTurn` on
`reducedGelbrichAmbiguitySet sys` (`standalone.tex:26-30`, `technicalities.tex:58`). -/
theorem engineerTurn_spec {sys : DRLQGSystem T n m p}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hsig : sig ∈ reducedGelbrichAmbiguitySet sys) :
    engineerTurn sys sig ∈ drlqgReducedGainSet sys ∧
      engineerTurn sys sig ∈ drlqgAugReducedGainSet sys ∧
      engineerTurn sys sig ∈ causalGainSet T m p ∧
      IsMinOn (fun K ↦ drlqgLinearCost sys K sig) (causalGainSet T m p) (engineerTurn sys sig) ∧
      IsMinOn (fun K ↦ drlqgLinearCost sys K sig) (drlqgReducedGainSet sys)
        (engineerTurn sys sig) ∧
      IsMinOn (fun K ↦ drlqgLinearCost sys K sig) (drlqgAugReducedGainSet sys)
        (engineerTurn sys sig) ∧
      ∀ K ∈ causalGainSet T m p,
        IsMinOn (fun U ↦ drlqgLinearCost sys U sig) (causalGainSet T m p) K →
          K = engineerTurn sys sig := by
  obtain ⟨hSx, hSv, hSw, -⟩ := posDef_of_mem_reducedGelbrichAmbiguitySet hsig
  have hmem_red : engineerTurn sys sig ∈ drlqgReducedGainSet sys :=
    purifiedBestGain_mem_reducedCausalGainSet sys.hP sys.hQ sys.hR sys.A sys.B sys.C hsig
      hSx.posSemidef hSv.posSemidef hSw
  have hmem_aug := drlqgReducedGainSet_subset_augReducedGainSet sys hmem_red
  obtain ⟨⟨hmem_full, hmin_full⟩, huniq⟩ :=
    purifiedBestGain_spec sys.hP sys.hQ sys.hR sys.A sys.B sys.C hSx.posSemidef hSv.posSemidef hSw
  exact ⟨hmem_red, hmem_aug, hmem_full, hmin_full,
    fun _ hK ↦ hmin_full (drlqgReducedGainSet_subset_causalGainSet sys hK),
    fun _ hK ↦ hmin_full (drlqgAugReducedGainSet_subset_causalGainSet sys hK),
    huniq⟩

/-- Any minimizer over `drlqgReducedGainSet sys` or `drlqgAugReducedGainSet sys` at
`sig ∈ reducedGelbrichAmbiguitySet sys` coincides with `engineerTurn sys sig`. -/
theorem eq_engineerTurn_of_isMinOn_reduced {sys : DRLQGSystem T n m p}
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)}
    (hX_lo : drlqgReducedGainSet sys ⊆ X) (hX_hi : X ⊆ causalGainSet T m p)
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hsig : sig ∈ reducedGelbrichAmbiguitySet sys)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ X)
    (hmin : IsMinOn (fun U ↦ drlqgLinearCost sys U sig) X K) :
    K = engineerTurn sys sig := by
  obtain ⟨hmem_red, -, -, hmin_full, -, -, huniq⟩ := engineerTurn_spec hsig
  have hle : drlqgLinearCost sys K sig ≤ drlqgLinearCost sys (engineerTurn sys sig) sig :=
    hmin (hX_lo hmem_red)
  exact huniq K (hX_hi hK) fun U hU ↦ hle.trans (hmin_full hU)

/-- **Component Devil's turn (`standalone.tex:40-66`)**: closed-form Gelbrich covariance maximizer
$\gamma_z^2 (\gamma_z I - P_z)^{-1} \widehat{\Sigma}_z (\gamma_z I - P_z)^{-1}$ when $P_z \neq 0$,
and reference covariance $\widehat{\Sigma}_z$ when $P_z = 0$. -/
def devilComponentTurn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef) {Pmat : Matrix ι ι ℝ} (hPmat : Pmat.PosSemidef)
    {r : ℝ} (hr : 0 < r) : Matrix ι ι ℝ := by
  classical
  exact if h : Nonempty ι ∧ Pmat ≠ 0 then
    @gelbrichCandidate ι _ _ Shat Pmat
      (@gelbrichDualParam ι _ _ h.1 Shat Pmat hShat hPmat h.2 r hr)
  else
    Shat

/-- Closed-form characterization, positive-definite membership, and trace optimality of
`devilComponentTurn` (`standalone.tex:40-66`, Nguyen et al. Prop. A.4(ii)–(iii)). -/
theorem devilComponentTurn_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef) {Pmat : Matrix ι ι ℝ} (hPmat : Pmat.PosSemidef)
    {r : ℝ} (hr : 0 < r) :
    devilComponentTurn hShat hPmat hr ∈
        gelbrichCovBallLowerBound Shat r (eigenvalueFloor hShat) ∧
      (∀ S ∈ gelbrichCovBall Shat r,
        (Pmat * S).trace ≤ (Pmat * devilComponentTurn hShat hPmat hr).trace) ∧
      (Pmat = 0 → devilComponentTurn hShat hPmat hr = Shat) ∧
      (∀ (hne : Nonempty ι) (hPne : Pmat ≠ 0),
        devilComponentTurn hShat hPmat hr =
          @gelbrichCandidate ι _ _ Shat Pmat
            (@gelbrichDualParam ι _ _ hne Shat Pmat hShat hPmat hPne r hr)) := by
  have hμ := algebraMap_eigenvalueFloor_le hShat
  unfold devilComponentTurn
  by_cases h : Nonempty ι ∧ Pmat ≠ 0
  · obtain ⟨hne, hPne⟩ := h
    have hcond : Nonempty ι ∧ Pmat ≠ 0 := ⟨hne, hPne⟩
    simp only [dite_eq_left hcond]
    exact ⟨@gelbrichCandidate_mem_gelbrichCovBallLowerBound ι _ _ hne _ _ hShat hPmat hPne _ hr _
        hμ,
      fun S hS ↦ @trace_mul_le_trace_mul_gelbrichCandidate ι _ _ hne _ _ hShat hPmat hPne _ hr S hS,
      fun h0 ↦ absurd h0 hPne,
      fun _ _ ↦ trivial⟩
  · simp only [dite_eq_right h]
    have hP0 : Pmat = 0 := by
      by_contra hPne
      have hne : Nonempty ι := by
        by_contra hempty
        have : IsEmpty ι := not_nonempty_iff.mp hempty
        exact hPne (Subsingleton.elim Pmat 0)
      exact h ⟨hne, hPne⟩
    exact ⟨self_mem_gelbrichCovBallLowerBound hShat.posSemidef hr.le hμ,
      fun _ _ ↦ by simp [hP0],
      fun _ ↦ trivial,
      fun hne hPne ↦ absurd ⟨hne, hPne⟩ h⟩

/-- **Devil's turn (`algo.tex:45-52`, `standalone.tex:32-66`)**: separable worst-case covariance
triple $(\Sigma_x^{\mathrm{max}}, \Sigma_v^{\mathrm{max}}, \Sigma_w^{\mathrm{max}})$ for gain
matrix $K$. -/
def devilTurn (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ :=
  (devilComponentTurn sys.hShatX
      (posSemidef_purifiedInitStateCostMat sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
        sys.A sys.B sys.C K) sys.hRadiusX,
   devilComponentTurn sys.hShatV
      (posSemidef_purifiedProcessCostMat sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
        sys.A sys.B sys.C K) sys.hRadiusV,
   devilComponentTurn sys.hShatW
      (posSemidef_purifiedMeasCostMat sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
        sys.A sys.B K) sys.hRadiusW)

/-- `devilTurn sys K` lies in `reducedGelbrichAmbiguitySet sys` and maximizes
`drlqgLinearCost sys K` over both `gelbrichAmbiguitySet sys` and
`reducedGelbrichAmbiguitySet sys` (`technicalities.tex:58`). -/
theorem devilTurn_spec (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    devilTurn sys K ∈ reducedGelbrichAmbiguitySet sys ∧
      devilTurn sys K ∈ gelbrichAmbiguitySet sys ∧
      IsMaxOn (drlqgLinearCost sys K) (gelbrichAmbiguitySet sys) (devilTurn sys K) ∧
      IsMaxOn (drlqgLinearCost sys K) (reducedGelbrichAmbiguitySet sys) (devilTurn sys K) := by
  have hx := devilComponentTurn_spec sys.hShatX
    (posSemidef_purifiedInitStateCostMat sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
      sys.A sys.B sys.C K) sys.hRadiusX
  have hv := devilComponentTurn_spec sys.hShatV
    (posSemidef_purifiedProcessCostMat sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
      sys.A sys.B sys.C K) sys.hRadiusV
  have hw := devilComponentTurn_spec sys.hShatW
    (posSemidef_purifiedMeasCostMat sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
      sys.A sys.B K) sys.hRadiusW
  have hmem_red : devilTurn sys K ∈ reducedGelbrichAmbiguitySet sys := ⟨hx.1, hv.1, hw.1⟩
  have hmem_full := reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hmem_red
  have hmax_full : IsMaxOn (drlqgLinearCost sys K) (gelbrichAmbiguitySet sys) (devilTurn sys K) :=
    fun sig hsig ↦ by
      change drlqgLinearCost sys K sig ≤ drlqgLinearCost sys K (devilTurn sys K)
      rw [drlqgLinearCost_def, drlqgLinearCost_def]
      exact add_le_add (add_le_add (hx.2.1 sig.1 hsig.1) (hv.2.1 sig.2.1 hsig.2.1))
        (hw.2.1 sig.2.2 hsig.2.2)
  exact ⟨hmem_red, hmem_full, hmax_full,
    fun sig hsig ↦ hmax_full (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsig)⟩

/-- Restricting the Devil's maximization from `gelbrichAmbiguitySet sys` to
`reducedGelbrichAmbiguitySet sys` preserves the maximum value and maximizers
(`technicalities.tex:52-58`). -/
theorem isMaxOn_gelbrichAmbiguitySet_iff_reduced {sys : DRLQGSystem T n m p}
    {K : Matrix (Fin T × m) (Fin T × p) ℝ}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} :
    IsMaxOn (drlqgLinearCost sys K) (gelbrichAmbiguitySet sys) sig ↔
      IsMaxOn (drlqgLinearCost sys K) (reducedGelbrichAmbiguitySet sys) sig := by
  refine ⟨fun hmax u hu ↦ hmax (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hu),
    fun hmax u hu ↦ ?_⟩
  obtain ⟨hmem_dev, -, hmax_dev, -⟩ := devilTurn_spec sys K
  exact (hmax_dev hu).trans (hmax hmem_dev)

end BestResponseTurns

/-! ### 2. Algorithm 1 (`algo:regularized-ibr`): Trajectory Predicate and Canonical Recursion -/

section RegularizedIBR

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- **Algorithm 1 (`algo:regularized-ibr`) relational trajectory specification**:
given engineer step sizes `α : ℕ → ℝ`, Devil step sizes `β : ℕ → ℝ`, and delay indicator
`δ : Bool` (`false` for simultaneous $\delta = 0$, `true` for alternating $\delta = 1$), a sequence
`(KSeq, sigSeq)` is a valid Regularized IBR trajectory when initialized at
`(0, nominalCovTriple sys)` and updated by damped best responses at every iteration `k`. -/
def IsRegularizedIBRTraj (sys : DRLQGSystem T n m p)
    (α β : ℕ → ℝ) (δ : Bool)
    (KSeq : ℕ → Matrix (Fin T × m) (Fin T × p) ℝ)
    (sigSeq : ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) : Prop :=
  KSeq 0 = 0 ∧
    sigSeq 0 = nominalCovTriple sys ∧
    ∀ k : ℕ,
      (∃ KBR ∈ causalGainSet T m p,
        IsMinOn (fun K ↦ drlqgLinearCost sys K (sigSeq k)) (causalGainSet T m p) KBR ∧
        KSeq (k + 1) = (1 - α k) • KSeq k + α k • KBR) ∧
      (∃ sigBR ∈ reducedGelbrichAmbiguitySet sys,
        IsMaxOn (drlqgLinearCost sys (cond δ (KSeq (k + 1)) (KSeq k)))
          (gelbrichAmbiguitySet sys) sigBR ∧
        sigSeq (k + 1) = (1 - β k) • sigSeq k + β k • sigBR)

/-- **Executable Regularized IBR iteration (`algo:regularized-ibr`)** using `engineerTurn` and
`devilTurn`. -/
def regularizedIBRIterate (sys : DRLQGSystem T n m p)
    (α β : ℕ → ℝ) (δ : Bool) :
    ℕ → Matrix (Fin T × m) (Fin T × p) ℝ × (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)
  | 0 => (0, nominalCovTriple sys)
  | k + 1 =>
      let cur := regularizedIBRIterate sys α β δ k
      let kBR := engineerTurn sys cur.2
      let kNext := (1 - α k) • cur.1 + α k • kBR
      let sigBR := devilTurn sys (cond δ kNext cur.1)
      let sigNext := (1 - β k) • cur.2 + β k • sigBR
      (kNext, sigNext)

/-- Initial state of `regularizedIBRIterate`. -/
@[simp, grind =]
theorem regularizedIBRIterate_zero (sys : DRLQGSystem T n m p) (α β : ℕ → ℝ) (δ : Bool) :
    regularizedIBRIterate sys α β δ 0 = (0, nominalCovTriple sys) :=
  rfl

/-- Step recurrence of `regularizedIBRIterate`. -/
@[simp, grind =]
theorem regularizedIBRIterate_succ (sys : DRLQGSystem T n m p) (α β : ℕ → ℝ) (δ : Bool) (k : ℕ) :
    regularizedIBRIterate sys α β δ (k + 1) =
      let cur := regularizedIBRIterate sys α β δ k
      let kBR := engineerTurn sys cur.2
      let kNext := (1 - α k) • cur.1 + α k • kBR
      let sigBR := devilTurn sys (cond δ kNext cur.1)
      let sigNext := (1 - β k) • cur.2 + β k • sigBR
      (kNext, sigNext) :=
  rfl

/-- Every `IsRegularizedIBRTraj` with step sizes `α k, β k ∈ [0, 1]` remains in the compact convex
domain `drlqgAugReducedGainSet sys ×ˢ reducedGelbrichAmbiguitySet sys` for all `k`, and its
engineer best response at step `k` is uniquely `engineerTurn sys (sigSeq k)`. -/
theorem mem_augReduced_of_isRegularizedIBRTraj {sys : DRLQGSystem T n m p}
    {α β : ℕ → ℝ} {δ : Bool}
    {KSeq : ℕ → Matrix (Fin T × m) (Fin T × p) ℝ}
    {sigSeq : ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (htraj : IsRegularizedIBRTraj sys α β δ KSeq sigSeq)
    (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ 1)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1) :
    (∀ k, KSeq k ∈ drlqgAugReducedGainSet sys ∧ sigSeq k ∈ reducedGelbrichAmbiguitySet sys) ∧
      ∀ k, KSeq (k + 1) = (1 - α k) • KSeq k + α k • engineerTurn sys (sigSeq k) := by
  have hmem : ∀ k,
      KSeq k ∈ drlqgAugReducedGainSet sys ∧ sigSeq k ∈ reducedGelbrichAmbiguitySet sys := by
    intro k
    induction k with
    | zero =>
        rw [htraj.1, htraj.2.1]
        exact ⟨zero_mem_drlqgAugReducedGainSet sys,
          nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys⟩
    | succ k ih =>
        obtain ⟨⟨KBR, hKBR_mem, hKBR_min, hK_step⟩, ⟨sigBR, hsigBR_mem, -, hsig_step⟩⟩ :=
          htraj.2.2 k
        obtain ⟨-, hBR_aug, -, -, -, -, huniq⟩ := engineerTurn_spec ih.2
        have hKBR_eq : KBR = engineerTurn sys (sigSeq k) := huniq KBR hKBR_mem hKBR_min
        refine ⟨?_, ?_⟩
        · rw [hK_step, hKBR_eq]
          exact (convex_drlqgAugReducedGainSet sys) ih.1 hBR_aug
            (sub_nonneg.mpr (hα_le k)) (hα_nn k) (by ring)
        · rw [hsig_step]
          exact (convex_reducedGelbrichAmbiguitySet sys) ih.2 hsigBR_mem
            (sub_nonneg.mpr (hβ_le k)) (hβ_nn k) (by ring)
  refine ⟨hmem, fun k ↦ ?_⟩
  obtain ⟨⟨KBR, hKBR_mem, hKBR_min, hK_step⟩, -⟩ := htraj.2.2 k
  obtain ⟨-, -, -, -, -, -, huniq⟩ := engineerTurn_spec (hmem k).2
  rw [hK_step, huniq KBR hKBR_mem hKBR_min]

/-- `regularizedIBRIterate` satisfies `IsRegularizedIBRTraj` whenever `β k ∈ [0, 1]` for all `k`. -/
theorem isRegularizedIBRTraj_regularizedIBRIterate (sys : DRLQGSystem T n m p)
    {α β : ℕ → ℝ} (δ : Bool)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1) :
    IsRegularizedIBRTraj sys α β δ
      (fun k ↦ (regularizedIBRIterate sys α β δ k).1)
      (fun k ↦ (regularizedIBRIterate sys α β δ k).2) := by
  have hsig_mem : ∀ k,
      (regularizedIBRIterate sys α β δ k).2 ∈ reducedGelbrichAmbiguitySet sys := by
    intro k
    induction k with
    | zero => exact nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys
    | succ k ih =>
        rw [regularizedIBRIterate_succ]
        dsimp only
        exact (convex_reducedGelbrichAmbiguitySet sys) ih (devilTurn_spec sys _).1
          (sub_nonneg.mpr (hβ_le k)) (hβ_nn k) (by ring)
  refine ⟨rfl, rfl, fun k ↦ ?_⟩
  obtain ⟨-, -, hK_mem, hK_min, -, -, -⟩ := engineerTurn_spec (hsig_mem k)
  obtain ⟨hsig_red, -, hsig_max, -⟩ := devilTurn_spec sys
    (cond δ (regularizedIBRIterate sys α β δ (k + 1)).1 (regularizedIBRIterate sys α β δ k).1)
  refine ⟨⟨engineerTurn sys (regularizedIBRIterate sys α β δ k).2, hK_mem, hK_min, rfl⟩,
    ⟨_, hsig_red, hsig_max, ?_⟩⟩
  cases δ <;> rfl

end RegularizedIBR

end Papers.arxiv_2410_22826

end
