module

public import Papers.arxiv_2410_01749.ContinuationStep

/-!
# Method of Continuation and Main Solvability Theorem (`arXiv:2410.01749`)

Formalization of Theorem 3.1 (`thm:3.1`, `eq:3.4`, `eq:3.6`), and the Remark 3.1 (`rmk:3.1`)
corollaries in Section 3 of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.existsUnique_perturbedFBSDESolution_one`,
  `Papers.arxiv_2410_01749.existsUnique_fbsdeSolution`,
  `Papers.arxiv_2410_01749.fbsdeSolution`: unique solvability of (`eq:1.1`) via continuation
  from `α = 0` to `α = 1`.
* `Papers.arxiv_2410_01749.fbsdeSolution_estimates_integral`,
  `Papers.arxiv_2410_01749.fbsdeSolution_sub_sq_integral_le`,
  `Papers.arxiv_2410_01749.fbsdeSolution_sq_integral_le`: $L^2$ growth (`eq:3.4`) and
  stability (`eq:3.6`) estimates of Theorem 3.1 with the same constant `K > 0`.
* `Papers.arxiv_2410_01749.existsUnique_fbsdeSolution_of_symmetric`,
  `Papers.arxiv_2410_01749.existsUnique_fbsdeSolution_of_scaled`: Remark 3.1 solvability
  under symmetric and scaled domination-monotonicity conditions.

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 3 (`thm:3.1`,
`eq:3.4`, `eq:3.6`, `rmk:3.1`, lines 662–720, 975–1040). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1. Global Solvability and Theorem 3.1 Estimates (`thm:3.1`, `eq:3.4`, `eq:3.6`) -/

section MainTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Unique solvability of the perturbed homotopy FBS$\Delta$E (`eq:3.8`) at `α = 1` for all
perturbation data `p : PerturbationSpace ℱ P n`. -/
theorem existsUnique_perturbedFBSDESolution_one [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C)
    (p : PerturbationSpace ℱ P n) :
    ∃! z : CoupledPathL2 ℱ P n,
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C 1 p z.fst z.snd := by
  obtain ⟨δ₀, hδ₀, hstep⟩ := existsUnique_perturbedFBSDESolution_step hw hcoeff hdm
  let M_steps : ℕ := Nat.ceil (1 / δ₀) + 1
  have hM_pos : (0 : ℝ) < M_steps := by positivity
  have hstep_len : 1 / (M_steps : ℝ) ∈ Set.Ioc (0 : ℝ) δ₀ := by
    refine ⟨by positivity, ?_⟩
    have hle : 1 / δ₀ ≤ (M_steps : ℝ) := (Nat.le_ceil (1 / δ₀)).trans (by simp [M_steps])
    exact (div_le_iff₀ hM_pos).mpr (((div_le_iff₀ hδ₀).mp hle).trans_eq (mul_comm _ _))
  have hind : ∀ k : ℕ, k ≤ M_steps → ∀ p₀ : PerturbationSpace ℱ P n,
      ∃! z : CoupledPathL2 ℱ P n,
        IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C
          ((k : ℝ) / M_steps) p₀ z.fst z.snd := by
    intro k
    induction k with
    | zero =>
      intro _ p₀
      simpa using existsUnique_perturbedFBSDESolution_zero ℱ P hw Λ Φ f b σ μ ν M G A B C hdm p₀
    | succ k ih =>
      intro hk p₀
      have hk_lt : k < M_steps := hk
      have hα₀ : (k : ℝ) / M_steps ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr hk_lt)⟩
      have hle1 : (k : ℝ) / M_steps + 1 / (M_steps : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hM_pos]; exact_mod_cast hk
      have heq : (k : ℝ) / M_steps + 1 / (M_steps : ℝ) = ((k + 1 : ℕ) : ℝ) / M_steps := by
        push_cast; rw [add_div]
      exact heq ▸ hstep ((k : ℝ) / M_steps) hα₀ (ih hk_lt.le) (1 / (M_steps : ℝ)) hstep_len hle1 p₀
  simpa [div_self hM_pos.ne'] using hind M_steps le_rfl p

/-- Existence and uniqueness of an adapted $L^2$ solution to the fully coupled nonlinear
FBS$\Delta$E (`eq:1.1`) under Assumptions 3.1 and 3.2 (`thm:3.1`). -/
theorem existsUnique_fbsdeSolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    ∃! z : CoupledPathL2 ℱ P n, IsFBSDESolution ℱ P w Λ Φ f b σ z.fst z.snd := by
  simpa only [isPerturbedFBSDESolution_one_zero] using
    existsUnique_perturbedFBSDESolution_one hw hcoeff hdm 0

/-- The unique adapted $L^2$ solution of (`eq:1.1`) under Assumptions 3.1 and 3.2 (`thm:3.1`). -/
noncomputable def fbsdeSolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    CoupledPathL2 ℱ P n :=
  Classical.choose (existsUnique_fbsdeSolution hw hcoeff hdm).exists

/-- `fbsdeSolution` satisfies `IsFBSDESolution`. -/
theorem fbsdeSolution_isFBSDESolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    IsFBSDESolution ℱ P w Λ Φ f b σ
      (fbsdeSolution hw hcoeff hdm).fst (fbsdeSolution hw hcoeff hdm).snd :=
  Classical.choose_spec (existsUnique_fbsdeSolution hw hcoeff hdm).exists

/-- Any solution of `IsFBSDESolution` coincides with `fbsdeSolution`. -/
theorem eq_fbsdeSolution_of_isFBSDESolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C)
    {z : CoupledPathL2 ℱ P n} (hz : IsFBSDESolution ℱ P w Λ Φ f b σ z.fst z.snd) :
    z = fbsdeSolution hw hcoeff hdm :=
  (existsUnique_fbsdeSolution hw hcoeff hdm).unique hz
    (fbsdeSolution_isFBSDESolution hw hcoeff hdm)

private lemma isFBSDECoeff_zero :
    IsFBSDECoeff ℱ P (0 : Vec n → Vec n) (0 : Ω → Vec n → Vec n)
      (0 : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) 0 0 1 := by
  rw [isFBSDECoeff_iff]
  refine ⟨zero_lt_one, fun _ ↦ stronglyMeasurable_zero.aestronglyMeasurable, MemLp.zero,
    fun _ _ _ _ ↦ ⟨stronglyMeasurable_zero.aestronglyMeasurable,
      stronglyMeasurable_zero.aestronglyMeasurable, stronglyMeasurable_zero.aestronglyMeasurable⟩,
    fun _ ↦ ⟨MemLp.zero, MemLp.zero, MemLp.zero⟩,
    fun _ _ ↦ by simp,
    ae_of_all P fun _ _ _ ↦ by simp,
    fun _ ↦ ae_of_all P fun _ _ _ ↦ by simp [tripleNorm_nonneg]⟩

private lemma isFBSDESolution_zero (w : Fin N → Ω → ℝ) :
    IsFBSDESolution ℱ P w (0 : Vec n → Vec n) (0 : Ω → Vec n → Vec n)
      (0 : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) 0 0 0 0 := by
  have h0 : ∀ j : Fin (N + 1),
      (((0 : SliceL2 ℱ P j (Vec n)) : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P] 0 := fun _ ↦
    sliceL2_zero_ae
  rw [isFBSDESolution_iff]
  refine ⟨(h0 0).mono fun _ h ↦ by simpa only [PiLp.zero_apply, Pi.zero_apply] using h,
    (h0 (Fin.last N)).mono fun _ h ↦ by simpa only [PiLp.zero_apply, Pi.zero_apply] using h,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · filter_upwards [h0 k.succ] with ω h
    simpa only [PiLp.zero_apply, Pi.zero_apply, smul_zero, add_zero] using h
  · filter_upwards [h0 k.castSucc] with ω h
    simpa only [PiLp.zero_apply, Pi.zero_apply, neg_zero] using h

private lemma isPerturbedFBSDESolution_of_comparison [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ Λ_bar : Vec n → Vec n} {Φ Φ_bar : Ω → Vec n → Vec n}
    {f b σ f_bar b_bar σ_bar : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L L_bar μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hcoeff_bar : IsFBSDECoeff ℱ P Λ_bar Φ_bar f_bar b_bar σ_bar L_bar)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)}
    (hsol_bar : IsFBSDESolution ℱ P w Λ_bar Φ_bar f_bar b_bar σ_bar x_bar y_bar) :
    let hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
    let hc_bar := (isFBSDECoeff_iff ℱ P Λ_bar Φ_bar f_bar b_bar σ_bar L_bar).mp hcoeff_bar
    let p_bar : PerturbationSpace ℱ P n := WithLp.toLp 2
      (Λ_bar (sliceZeroIso ℱ P (y_bar 0)) - Λ (sliceZeroIso ℱ P (y_bar 0)),
        WithLp.toLp 2 (terminalPhiSliceL2 hcoeff_bar (x_bar (Fin.last N)) -
            terminalPhiSliceL2 hcoeff (x_bar (Fin.last N)),
          WithLp.toLp 2 (WithLp.toLp 2 fun k : Fin N ↦
              tripleLiftSliceL2 (f_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).1)
                  (hc_bar.2.2.2.2.1 k).1 hc_bar.1.le
                  ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
                  (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1)
                  (hc.2.2.2.2.1 k).1 hc.1.le
                  ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
                  (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k),
            WithLp.toLp 2 (WithLp.toLp 2 fun k : Fin N ↦
                tripleLiftSliceL2 (b_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.1)
                    (hc_bar.2.2.2.2.1 k).2.1 hc_bar.1.le
                    ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                  tripleLiftSliceL2 (b k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1)
                    (hc.2.2.2.2.1 k).2.1 hc.1.le
                    ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k),
              WithLp.toLp 2 fun k : Fin N ↦
                tripleLiftSliceL2 (σ_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.2)
                    (hc_bar.2.2.2.2.1 k).2.2 hc_bar.1.le
                    ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                  tripleLiftSliceL2 (σ k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2)
                    (hc.2.2.2.2.1 k).2.2 hc.1.le
                    ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k)))))
    IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C 1 p_bar x_bar y_bar := by
  intro hc hc_bar p_bar
  rw [isFBSDESolution_iff] at hsol_bar
  rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff]
  refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · filter_upwards [hsol_bar.1, coeFn_eq_sliceZeroIso ℱ P (y_bar 0)] with ω hω hy0
    simp only [homotopyΛ_apply, sub_self, zero_mul, zero_smul, sub_zero, one_smul, p_bar,
      WithLp.toLp_fst]
    rw [hω, hy0]; abel
  · have hφ := sliceL2_sub_ae (coeFn_terminalPhiSliceL2 hcoeff_bar (x_bar (Fin.last N)))
      (coeFn_terminalPhiSliceL2 hcoeff (x_bar (Fin.last N)))
    filter_upwards [hsol_bar.2.1, hφ] with ω hω hΦ
    have hp1 : p_bar.snd.fst = terminalPhiSliceL2 hcoeff_bar (x_bar (Fin.last N)) -
        terminalPhiSliceL2 hcoeff (x_bar (Fin.last N)) := rfl
    change _ = homotopyΦ ν G Φ 1 ω _ +
      ((p_bar.snd.fst : SliceL2 ℱ P (Fin.last N) (Vec n)) : Lp _ 2 P) ω
    rw [hp1, hω, hΦ]
    simp only [homotopyΦ_apply, sub_self, zero_mul, zero_smul, add_zero, one_smul]
    abel
  · have hb_ae := sliceL2_sub_ae
      (coeFn_tripleLiftSliceL2 (b_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.1)
        (hc_bar.2.2.2.2.1 k).2.1 hc_bar.1.le
        ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
        (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
      (coeFn_tripleLiftSliceL2 (b k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1)
        (hc.2.2.2.2.1 k).2.1 hc.1.le
        ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
        (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
    have hσ_ae := sliceL2_sub_ae
      (coeFn_tripleLiftSliceL2 (σ_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.2)
        (hc_bar.2.2.2.2.1 k).2.2 hc_bar.1.le
        ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
        (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
      (coeFn_tripleLiftSliceL2 (σ k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2)
        (hc.2.2.2.2.1 k).2.2 hc.1.le
        ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
        (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
    filter_upwards [hsol_bar.2.2.1 k, hb_ae, hσ_ae, coeFn_bsdeCondExp y_bar,
      coeFn_bsdeCondCov hw y_bar] with ω hω hbω hσω hy' hz'
    have hpψ : p_bar.snd.snd.snd.fst k =
        tripleLiftSliceL2 (b_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.1)
            (hc_bar.2.2.2.2.1 k).2.1 hc_bar.1.le
            ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
          tripleLiftSliceL2 (b k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1)
            (hc.2.2.2.2.1 k).2.1 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) := rfl
    have hpγ : p_bar.snd.snd.snd.snd k =
        tripleLiftSliceL2 (σ_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.2)
            (hc_bar.2.2.2.2.1 k).2.2 hc_bar.1.le
            ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
          tripleLiftSliceL2 (σ k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2)
            (hc.2.2.2.2.1 k).2.2 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) := rfl
    change _ = (homotopyB μ B C b 1 k ω _ _ _ +
        ((p_bar.snd.snd.snd.fst k : SliceL2 ℱ P k.castSucc (Vec n)) : Lp _ 2 P) ω) +
      w k ω • (homotopySigma μ B C σ 1 k ω _ _ _ +
        ((p_bar.snd.snd.snd.snd k : SliceL2 ℱ P k.castSucc (Vec n)) : Lp _ 2 P) ω)
    rw [hpψ, hpγ, hω, hbω, hσω, ← hy', ← hz']
    simp only [homotopyB_apply, homotopySigma_apply, sub_self, zero_mul, zero_smul, sub_zero,
      one_smul]; module
  · have hf_ae := sliceL2_sub_ae
      (coeFn_tripleLiftSliceL2 (f_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).1)
        (hc_bar.2.2.2.2.1 k).1 hc_bar.1.le
        ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
        (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
      (coeFn_tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1)
        (hc.2.2.2.2.1 k).1 hc.1.le
        ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
        (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
    filter_upwards [hsol_bar.2.2.2 k, hf_ae, coeFn_bsdeCondExp y_bar,
      coeFn_bsdeCondCov hw y_bar] with ω hω hfω hy' hz'
    have hpφ : p_bar.snd.snd.fst k =
        tripleLiftSliceL2 (f_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).1)
            (hc_bar.2.2.2.2.1 k).1 hc_bar.1.le
            ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
          tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1)
            (hc.2.2.2.2.1 k).1 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) := rfl
    change _ = -(homotopyF ν A f 1 k ω _ _ _ +
      ((p_bar.snd.snd.fst k : SliceL2 ℱ P k.castSucc (Vec n)) : Lp _ 2 P) ω)
    rw [hpφ, hω, hfω, ← hy', ← hz']
    simp only [homotopyF_apply, sub_self, zero_mul, zero_smul, sub_zero, one_smul]; module

/-- Theorem 3.1 growth (`eq:3.4`) and comparison stability (`eq:3.6`) estimates for solutions of
(`eq:1.1`) sharing the same positive constant `K > 0`. -/
theorem fbsdeSolution_estimates_integral [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C)
    {x y : AdaptedPathL2 ℱ P (Vec n)}
    (hsol : IsFBSDESolution ℱ P w Λ Φ f b σ x y) :
    ∃ K > 0,
      (∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω‖ ^ 2 +
          ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P ≤
        K * (‖Λ 0‖ ^ 2 + ∫ ω, ‖Φ ω 0‖ ^ 2 ∂P +
          ∫ ω, (∑ k : Fin N, ‖f k ω 0 0 0‖ ^ 2 + ∑ k : Fin N, ‖b k ω 0 0 0‖ ^ 2 +
            ∑ k : Fin N, ‖σ k ω 0 0 0‖ ^ 2) ∂P)) ∧
      (∀ (Λ_bar : Vec n → Vec n) (Φ_bar : Ω → Vec n → Vec n)
        (f_bar b_bar σ_bar : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (L_bar : ℝ),
        IsFBSDECoeff ℱ P Λ_bar Φ_bar f_bar b_bar σ_bar L_bar →
        ∀ (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)),
          IsFBSDESolution ℱ P w Λ_bar Φ_bar f_bar b_bar σ_bar x_bar y_bar →
          ∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω -
              (x_bar k : Lp (Vec n) 2 P) ω‖ ^ 2 +
            ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω -
              (y_bar k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P ≤
            K * (∫ ω, ‖Λ ((y_bar 0 : Lp (Vec n) 2 P) ω) -
                Λ_bar ((y_bar 0 : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P +
              ∫ ω, ‖Φ ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω) -
                Φ_bar ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P +
              ∫ ω, (∑ k : Fin N, ‖f k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                    (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                      shiftedFiltration ℱ k.castSucc] ω)
                    (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                      shiftedFiltration ℱ k.castSucc] ω) -
                  f_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                    (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                      shiftedFiltration ℱ k.castSucc] ω)
                    (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                      shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
                ∑ k : Fin N, ‖b k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                    (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                      shiftedFiltration ℱ k.castSucc] ω)
                    (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                      shiftedFiltration ℱ k.castSucc] ω) -
                  b_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                    (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                      shiftedFiltration ℱ k.castSucc] ω)
                    (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                      shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
                ∑ k : Fin N, ‖σ k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                    (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                      shiftedFiltration ℱ k.castSucc] ω)
                    (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                      shiftedFiltration ℱ k.castSucc] ω) -
                  σ_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                    (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                      shiftedFiltration ℱ k.castSucc] ω)
                    (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                      shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2) ∂P)) := by
  obtain ⟨K, hK, hstab⟩ := perturbedFBSDESolution_sub_sq_integral_le hw hcoeff hdm
  have hcomp : ∀ (Λ_bar : Vec n → Vec n) (Φ_bar : Ω → Vec n → Vec n)
      (f_bar b_bar σ_bar : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (L_bar : ℝ),
      IsFBSDECoeff ℱ P Λ_bar Φ_bar f_bar b_bar σ_bar L_bar →
      ∀ (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)),
        IsFBSDESolution ℱ P w Λ_bar Φ_bar f_bar b_bar σ_bar x_bar y_bar →
        ∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω -
            (x_bar k : Lp (Vec n) 2 P) ω‖ ^ 2 +
          ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω -
            (y_bar k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P ≤
          K * (∫ ω, ‖Λ ((y_bar 0 : Lp (Vec n) 2 P) ω) -
              Λ_bar ((y_bar 0 : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P +
            ∫ ω, ‖Φ ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω) -
              Φ_bar ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P +
            ∫ ω, (∑ k : Fin N, ‖f k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω) -
                f_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
              ∑ k : Fin N, ‖b k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω) -
                b_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
              ∑ k : Fin N, ‖σ k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω) -
                σ_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2) ∂P) := by
    intro Λ_bar Φ_bar f_bar b_bar σ_bar L_bar hcoeff_bar x_bar y_bar hsol_bar
    have hsol0 := (isPerturbedFBSDESolution_one_zero ℱ P w Λ Φ f b σ μ ν M G A B C x y).mpr hsol
    have hsol_p := isPerturbedFBSDESolution_of_comparison hw hcoeff hcoeff_bar
      (μ := μ) (ν := ν) (M := M) (G := G) (A := A) (B := B) (C := C) hsol_bar
    have hest := hstab 1 ⟨zero_le_one, le_rfl⟩ 0 _ (WithLp.toLp 2 (x, y))
      (WithLp.toLp 2 (x_bar, y_bar)) hsol0 hsol_p
    refine hest.trans_eq (congrArg (K * ·) ?_)
    have h0_eq : ‖(0 : PerturbationSpace ℱ P n).fst -
          (Λ_bar (sliceZeroIso ℱ P (y_bar 0)) - Λ (sliceZeroIso ℱ P (y_bar 0)))‖ ^ 2 =
        ∫ ω, ‖Λ ((y_bar 0 : Lp (Vec n) 2 P) ω) -
          Λ_bar ((y_bar 0 : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P := by
      have hae : (fun ω ↦ ‖Λ ((y_bar 0 : Lp (Vec n) 2 P) ω) -
          Λ_bar ((y_bar 0 : Lp (Vec n) 2 P) ω)‖ ^ 2) =ᵐ[P]
          fun _ ↦ ‖Λ (sliceZeroIso ℱ P (y_bar 0)) - Λ_bar (sliceZeroIso ℱ P (y_bar 0))‖ ^ 2 :=
        (coeFn_eq_sliceZeroIso ℱ P (y_bar 0)).mono fun _ hω ↦ by dsimp only; rw [hω]
      rw [integral_congr_ae hae, integral_const, WithLp.zero_fst, zero_sub, norm_neg,
        norm_sub_rev]
      simp
    have h1_eq : ∫ ω, ‖((0 : TerminalL2 ℱ P (Vec n)) : Lp (Vec n) 2 P) ω -
          ((terminalPhiSliceL2 hcoeff_bar (x_bar (Fin.last N)) -
            terminalPhiSliceL2 hcoeff (x_bar (Fin.last N)) :
              TerminalL2 ℱ P (Vec n)) : Lp (Vec n) 2 P) ω‖ ^ 2 ∂P =
        ∫ ω, ‖Φ ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω) -
          Φ_bar ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [sliceL2_zero_ae (ℱ := ℱ) (P := P) (k := Fin.last N) (H := Vec n),
        sliceL2_sub_ae (coeFn_terminalPhiSliceL2 hcoeff_bar (x_bar (Fin.last N)))
          (coeFn_terminalPhiSliceL2 hcoeff (x_bar (Fin.last N)))] with ω h0 hsub
      simp only [Pi.zero_apply] at h0; rw [h0, hsub, zero_sub, norm_neg, norm_sub_rev]
    have hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
    have hc_bar := (isFBSDECoeff_iff ℱ P Λ_bar Φ_bar f_bar b_bar σ_bar L_bar).mp hcoeff_bar
    have h2_eq : ∫ ω, (∑ k : Fin N, ‖((0 : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω -
              ((tripleLiftSliceL2 (f_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).1)
                    (hc_bar.2.2.2.2.1 k).1 hc_bar.1.le
                    ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                  tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1)
                    (hc.2.2.2.2.1 k).1 hc.1.le
                    ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) :
                SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω‖ ^ 2 +
            ∑ k : Fin N, ‖((0 : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω -
              ((tripleLiftSliceL2 (b_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.1)
                    (hc_bar.2.2.2.2.1 k).2.1 hc_bar.1.le
                    ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                  tripleLiftSliceL2 (b k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1)
                    (hc.2.2.2.2.1 k).2.1 hc.1.le
                    ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) :
                SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω‖ ^ 2 +
            ∑ k : Fin N, ‖((0 : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω -
              ((tripleLiftSliceL2 (σ_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.2)
                    (hc_bar.2.2.2.2.1 k).2.2 hc_bar.1.le
                    ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                  tripleLiftSliceL2 (σ k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2)
                    (hc.2.2.2.2.1 k).2.2 hc.1.le
                    ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
                    (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) :
                SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P =
        ∫ ω, (∑ k : Fin N, ‖f k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω) -
              f_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
            ∑ k : Fin N, ‖b k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω) -
              b_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
            ∑ k : Fin N, ‖σ k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω) -
              σ_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun k : Fin N ↦
          sliceL2_zero_ae (ℱ := ℱ) (P := P) (k := k.castSucc) (H := Vec n),
        ae_all_iff.mpr fun k ↦ sliceL2_sub_ae
          (coeFn_tripleLiftSliceL2 (f_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).1)
            (hc_bar.2.2.2.2.1 k).1 hc_bar.1.le
            ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
          (coeFn_tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1)
            (hc.2.2.2.2.1 k).1 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k)),
        ae_all_iff.mpr fun k ↦ sliceL2_sub_ae
          (coeFn_tripleLiftSliceL2 (b_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.1)
            (hc_bar.2.2.2.2.1 k).2.1 hc_bar.1.le
            ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
          (coeFn_tripleLiftSliceL2 (b k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1)
            (hc.2.2.2.2.1 k).2.1 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k)),
        ae_all_iff.mpr fun k ↦ sliceL2_sub_ae
          (coeFn_tripleLiftSliceL2 (σ_bar k) (fun a c d ↦ (hc_bar.2.2.2.1 k a c d).2.2)
            (hc_bar.2.2.2.2.1 k).2.2 hc_bar.1.le
            ((hc_bar.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
          (coeFn_tripleLiftSliceL2 (σ k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2)
            (hc.2.2.2.2.1 k).2.2 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
            (x_bar k.castSucc) (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k)),
        ae_all_iff.mpr fun k ↦ coeFn_bsdeCondExp (j := k) y_bar,
        ae_all_iff.mpr fun k ↦ coeFn_bsdeCondCov hw (j := k) y_bar]
        with ω h0 hf hb hσ hy' hz'
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        refine Finset.sum_congr rfl fun k _ ↦ ?_
      · have h0k := h0 k; simp only [Pi.zero_apply] at h0k
        rw [h0k, hf k, ← hy' k, ← hz' k, zero_sub, norm_neg, norm_sub_rev]
      · have h0k := h0 k; simp only [Pi.zero_apply] at h0k
        rw [h0k, hb k, ← hy' k, ← hz' k, zero_sub, norm_neg, norm_sub_rev]
      · have h0k := h0 k; simp only [Pi.zero_apply] at h0k
        rw [h0k, hσ k, ← hy' k, ← hz' k, zero_sub, norm_neg, norm_sub_rev]
    rw [← h0_eq, ← h1_eq, ← h2_eq]; rfl
  refine ⟨K, hK, ?_, hcomp⟩
  have hz := hcomp 0 0 0 0 0 1 isFBSDECoeff_zero 0 0 (isFBSDESolution_zero w)
  have hx0 : ∀ j : Fin (N + 1),
      (((0 : AdaptedPathL2 ℱ P (Vec n)) j : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P] 0 := fun _ ↦
    sliceL2_zero_ae
  have hy'0 : ∀ k : Fin N,
      P[(((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) : Ω → Vec n) |
        shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0 := fun k ↦
    (coeFn_bsdeCondExp (j := k) 0).symm.trans <| by
      rw [bsdeCondExp_apply, PiLp.zero_apply, map_zero]; exact sliceL2_zero_ae
  have hz'0 : ∀ k : Fin N,
      P[fun ω' ↦ w k ω' • ((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) ω' |
        shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0 := fun k ↦
    (coeFn_bsdeCondCov hw (j := k) 0).symm.trans <| by
      rw [bsdeCondCov_apply, PiLp.zero_apply, map_zero]; exact sliceL2_zero_ae
  have hL : ∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω‖ ^ 2 +
      ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P =
      ∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω -
          ((0 : AdaptedPathL2 ℱ P (Vec n)) k : Lp (Vec n) 2 P) ω‖ ^ 2 +
        ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω -
          ((0 : AdaptedPathL2 ℱ P (Vec n)) k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hx0] with ω h0
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · have hk := h0 k; simp only [Pi.zero_apply] at hk; rw [hk, sub_zero]
    · have hk := h0 k; simp only [Pi.zero_apply] at hk; rw [hk, sub_zero]
  have hR0 : ∫ ω, ‖Λ (((0 : AdaptedPathL2 ℱ P (Vec n)) 0 : Lp (Vec n) 2 P) ω) -
        (0 : Vec n → Vec n) (((0 : AdaptedPathL2 ℱ P (Vec n)) 0 : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P =
      ‖Λ 0‖ ^ 2 := by
    simp only [Pi.zero_apply]
    have hae : (fun ω ↦ ‖Λ (((0 : AdaptedPathL2 ℱ P (Vec n)) 0 : Lp (Vec n) 2 P) ω) -
        0‖ ^ 2) =ᵐ[P] fun _ ↦ ‖Λ 0‖ ^ 2 := by
      filter_upwards [hx0 0] with ω h
      simp only [Pi.zero_apply] at h; rw [h, sub_zero]
    rw [integral_congr_ae hae, integral_const]; simp
  have hR1 : ∫ ω, ‖Φ ω (((0 : AdaptedPathL2 ℱ P (Vec n)) (Fin.last N) : Lp _ 2 P) ω) -
        0‖ ^ 2 ∂P = ∫ ω, ‖Φ ω 0‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hx0 (Fin.last N)] with ω h
    simp only [Pi.zero_apply] at h; rw [h, sub_zero]
  have hR2 : ∫ ω, (∑ k : Fin N, ‖f k ω (((0 : AdaptedPathL2 ℱ P (Vec n)) k.castSucc :
              Lp (Vec n) 2 P) ω)
            (P[(((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) : Ω → _) |
              shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • ((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) - 0‖ ^ 2 +
          ∑ k : Fin N, ‖b k ω (((0 : AdaptedPathL2 ℱ P (Vec n)) k.castSucc : Lp (Vec n) 2 P) ω)
            (P[(((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) : Ω → _) |
              shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • ((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) - 0‖ ^ 2 +
          ∑ k : Fin N, ‖σ k ω (((0 : AdaptedPathL2 ℱ P (Vec n)) k.castSucc : Lp (Vec n) 2 P) ω)
            (P[(((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) : Ω → _) |
              shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • ((0 : AdaptedPathL2 ℱ P (Vec n)) k.succ : Lp (Vec n) 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) - 0‖ ^ 2) ∂P =
      ∫ ω, (∑ k : Fin N, ‖f k ω 0 0 0‖ ^ 2 + ∑ k : Fin N, ‖b k ω 0 0 0‖ ^ 2 +
        ∑ k : Fin N, ‖σ k ω 0 0 0‖ ^ 2) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hx0, ae_all_iff.mpr hy'0, ae_all_iff.mpr hz'0]
      with ω h0 hy0 hz0
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      refine Finset.sum_congr rfl fun k _ ↦ ?_
    · have h0k := h0 k.castSucc; have hy0k := hy0 k; have hz0k := hz0 k
      simp only [Pi.zero_apply] at h0k hy0k hz0k; rw [h0k, hy0k, hz0k, sub_zero]
    · have h0k := h0 k.castSucc; have hy0k := hy0 k; have hz0k := hz0 k
      simp only [Pi.zero_apply] at h0k hy0k hz0k; rw [h0k, hy0k, hz0k, sub_zero]
    · have h0k := h0 k.castSucc; have hy0k := hy0 k; have hz0k := hz0 k
      simp only [Pi.zero_apply] at h0k hy0k hz0k; rw [h0k, hy0k, hz0k, sub_zero]
  rw [hL, ← hR0, ← hR1, ← hR2]
  exact hz

/-- Bochner-integral $L^2$ growth estimate (`thm:3.1`, `eq:3.4`) for solutions of (`eq:1.1`). -/
theorem fbsdeSolution_sq_integral_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C)
    {x y : AdaptedPathL2 ℱ P (Vec n)} (hsol : IsFBSDESolution ℱ P w Λ Φ f b σ x y) :
    ∃ K > 0,
      ∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω‖ ^ 2 +
          ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P ≤
        K * (‖Λ 0‖ ^ 2 + ∫ ω, ‖Φ ω 0‖ ^ 2 ∂P +
          ∫ ω, (∑ k : Fin N, ‖f k ω 0 0 0‖ ^ 2 + ∑ k : Fin N, ‖b k ω 0 0 0‖ ^ 2 +
            ∑ k : Fin N, ‖σ k ω 0 0 0‖ ^ 2) ∂P) :=
  let ⟨K, hK, hgrowth, _⟩ := fbsdeSolution_estimates_integral hw hcoeff hdm hsol
  ⟨K, hK, hgrowth⟩

/-- Bochner-integral $L^2$ comparison stability estimate (`thm:3.1`, `eq:3.6`) for (`eq:1.1`). -/
theorem fbsdeSolution_sub_sq_integral_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C)
    {x y : AdaptedPathL2 ℱ P (Vec n)} (hsol : IsFBSDESolution ℱ P w Λ Φ f b σ x y) :
    ∃ K > 0, ∀ (Λ_bar : Vec n → Vec n) (Φ_bar : Ω → Vec n → Vec n)
      (f_bar b_bar σ_bar : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (L_bar : ℝ),
      IsFBSDECoeff ℱ P Λ_bar Φ_bar f_bar b_bar σ_bar L_bar →
      ∀ (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)),
        IsFBSDESolution ℱ P w Λ_bar Φ_bar f_bar b_bar σ_bar x_bar y_bar →
        ∫ ω, (∑ k : Fin (N + 1), ‖(x k : Lp (Vec n) 2 P) ω -
            (x_bar k : Lp (Vec n) 2 P) ω‖ ^ 2 +
          ∑ k : Fin (N + 1), ‖(y k : Lp (Vec n) 2 P) ω -
            (y_bar k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P ≤
          K * (∫ ω, ‖Λ ((y_bar 0 : Lp (Vec n) 2 P) ω) -
              Λ_bar ((y_bar 0 : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P +
            ∫ ω, ‖Φ ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω) -
              Φ_bar ω ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)‖ ^ 2 ∂P +
            ∫ ω, (∑ k : Fin N, ‖f k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω) -
                f_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
              ∑ k : Fin N, ‖b k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω) -
                b_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 +
              ∑ k : Fin N, ‖σ k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω) -
                σ_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
                  (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
                    shiftedFiltration ℱ k.castSucc] ω)
                  (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
                    shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2) ∂P) :=
  let ⟨K, hK, _, hcomp⟩ := fbsdeSolution_estimates_integral hw hcoeff hdm hsol
  ⟨K, hK, hcomp⟩

end MainTheorem

/-! ### 2. Remark 3.1 Solvability Corollaries (`rmk:3.1`) -/

section RemarkCorollaries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Unique solvability of (`eq:1.1`) under symmetric domination-monotonicity (`rmk:3.1`-(ii),
`eq:3.3`), via backward-component negation `y ↦ -y`. -/
theorem existsUnique_fbsdeSolution_of_symmetric [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsSymmetricDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    ∃! z : CoupledPathL2 ℱ P n, IsFBSDESolution ℱ P w Λ Φ f b σ z.fst z.snd := by
  obtain ⟨z, hz, huniq⟩ :=
    existsUnique_fbsdeSolution hw hcoeff.negBackward hdm.negBackward
  refine ⟨WithLp.toLp 2 (z.fst, -z.snd),
    (isFBSDESolution_negBackward hw).mpr
      (by simpa only [WithLp.toLp_fst, WithLp.toLp_snd, neg_neg] using hz),
    fun z' hz' ↦ ?_⟩
  have heq := huniq (WithLp.toLp 2 (z'.fst, -z'.snd)) ((isFBSDESolution_negBackward hw).mp hz')
  have hfst : z'.fst = z.fst :=
    (congrArg (fun u : CoupledPathL2 ℱ P n ↦ u.fst) heq :
      (WithLp.toLp 2 (z'.fst, -z'.snd)).fst = z.fst)
  have hsnd : z'.snd = -z.snd := calc
    z'.snd = -(-z'.snd) := (neg_neg _).symm
    _ = -(WithLp.toLp 2 (z'.fst, -z'.snd)).snd := rfl
    _ = -z.snd := by rw [congrArg (fun u : CoupledPathL2 ℱ P n ↦ u.snd) heq]
  exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)

/-- Unique solvability of (`eq:1.1`) under scaled domination-monotonicity (`rmk:3.1`-(i)) with
arbitrary domination factor `K > 0`. -/
theorem existsUnique_fbsdeSolution_of_scaled [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν K : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotoneScaled ℱ P Λ Φ f b σ μ ν M G A B C K) :
    ∃! z : CoupledPathL2 ℱ P n, IsFBSDESolution ℱ P w Λ Φ f b σ z.fst z.snd :=
  existsUnique_fbsdeSolution hw hcoeff hdm.to_isDominationMonotone

end RemarkCorollaries

end Papers.arxiv_2410_01749
