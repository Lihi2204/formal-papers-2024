module

public import Papers.arxiv_2410_01749.APrioriEstimate

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuation Step Lemma for Fully Coupled FBS$\Delta$Es (`arXiv:2410.01749`)

Formalization of Lemma 3.3 (`lem:3.3`) in Section 3 of Zhipeng Niu, Qingxin Meng, Xun Li, and
Maoning Tang, *Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights*
(`arXiv:2410.01749`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.existsUnique_perturbedFBSDESolution_step`: continuation step lemma
  (`lem:3.3`) via Banach's fixed-point theorem (`ContractingWith`) for an absolute step size
  `δ₀ > 0` independent of `α₀ ∈ [0, 1)` and perturbation data.

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 3 (`lem:3.3`,
lines 662–720, 975–1010). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)
local notation "Tri" n:max =>
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

section ContinuationStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

private noncomputable def incrMap [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (μ ν : ℝ)
    (M : Matrix (Fin m_bar) (Fin n) ℝ) {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P)
    (z : CoupledPathL2 ℱ P n) : PerturbationSpace ℱ P n :=
  let hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  let hL : 0 ≤ L := hc.1.le
  let hgm := hc.2.2.2.1; let hg0 := hc.2.2.2.2.1; let hgL := hc.2.2.2.2.2.2.2
  let y0 := sliceZeroIso ℱ P (z.snd 0); let xN := z.fst (Fin.last N)
  let ξ_inc : Vec n := Λ y0 + μ • euclMul (Mᵀ * M) y0
  let η_inc : TerminalL2 ℱ P (Vec n) :=
    terminalPhiSliceL2 hcoeff xN -
      ν • sliceL2EuclMul (aesm_transpose hGm) (memLp_top_transpose hGm hGL)
        (sliceL2EuclMul hGm hGL xN)
  let φ_inc : AdaptedStepL2 ℱ P (Vec n) := WithLp.toLp 2 fun k : Fin N ↦
    tripleLiftSliceL2 (f k) (fun a c d ↦ (hgm k a c d).1) (hg0 k).1 hL
        ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
        (z.fst k.castSucc) (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) +
      ν • sliceL2EuclMul (aesm_transpose (hAm k)) (memLp_top_transpose (hAm k) (hAL k))
        (sliceL2EuclMul (hAm k) (hAL k) (z.fst k.castSucc))
  let ψ_inc : AdaptedStepL2 ℱ P (Vec n) := WithLp.toLp 2 fun k : Fin N ↦
    let q := sliceL2EuclMul (hBm k) (hBL k) (bsdeCondExp ℱ P z.snd k) +
      sliceL2EuclMul (hCm k) (hCL k) (bsdeCondCov ℱ P hw z.snd k)
    tripleLiftSliceL2 (b k) (fun a c d ↦ (hgm k a c d).2.1) (hg0 k).2.1 hL
        ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
        (z.fst k.castSucc) (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) +
      μ • sliceL2EuclMul (aesm_transpose (hBm k)) (memLp_top_transpose (hBm k) (hBL k)) q
  let γ_inc : AdaptedStepL2 ℱ P (Vec n) := WithLp.toLp 2 fun k : Fin N ↦
    let q := sliceL2EuclMul (hBm k) (hBL k) (bsdeCondExp ℱ P z.snd k) +
      sliceL2EuclMul (hCm k) (hCL k) (bsdeCondCov ℱ P hw z.snd k)
    tripleLiftSliceL2 (σ k) (fun a c d ↦ (hgm k a c d).2.2) (hg0 k).2.2 hL
        ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
        (z.fst k.castSucc) (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) +
      μ • sliceL2EuclMul (aesm_transpose (hCm k)) (memLp_top_transpose (hCm k) (hCL k)) q
  WithLp.toLp 2
    (ξ_inc, WithLp.toLp 2 (η_inc, WithLp.toLp 2 (φ_inc, WithLp.toLp 2 (ψ_inc, γ_inc))))

private lemma isPerturbedFBSDESolution_add_iff [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (μ ν : ℝ)
    (M : Matrix (Fin m_bar) (Fin n) ℝ) {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P)
    (α₀ δ : ℝ) (p : PerturbationSpace ℱ P n) (z : CoupledPathL2 ℱ P n) :
    IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C (α₀ + δ) p z.fst z.snd ↔
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α₀
        (p + δ • incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL z) z.fst z.snd := by
  let q_pt := incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL z
  have h1 : (((z.fst 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      homotopyΛ μ M Λ (α₀ + δ) ((z.snd 0 : Lp (Vec n) 2 P) ω) + p.fst) ↔
      (((z.fst 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        homotopyΛ μ M Λ α₀ ((z.snd 0 : Lp (Vec n) 2 P) ω) + (p + δ • q_pt).fst) := by
    have hae : (fun ω ↦ homotopyΛ μ M Λ (α₀ + δ) ((z.snd 0 : Lp (Vec n) 2 P) ω) + p.fst) =ᵐ[P]
        fun ω ↦ homotopyΛ μ M Λ α₀ ((z.snd 0 : Lp (Vec n) 2 P) ω) + (p + δ • q_pt).fst := by
      filter_upwards [coeFn_eq_sliceZeroIso ℱ P (z.snd 0)] with ω hy0
      simp only [q_pt, incrMap, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst,
        homotopyΛ_add, hy0]; abel
    exact ⟨fun h ↦ h.trans hae, fun h ↦ h.trans hae.symm⟩
  have h2 : (((z.snd (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      homotopyΦ ν G Φ (α₀ + δ) ω ((z.fst (Fin.last N) : Lp (Vec n) 2 P) ω) +
        ((p.snd.fst : Lp (Vec n) 2 P) ω)) ↔
      (((z.snd (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        homotopyΦ ν G Φ α₀ ω ((z.fst (Fin.last N) : Lp (Vec n) 2 P) ω) +
          (((p + δ • q_pt).snd.fst : Lp (Vec n) 2 P) ω)) := by
    have hη_ae := sliceL2_add_ae (u₁ := p.snd.fst) (u₂ := δ • q_pt.snd.fst) EventuallyEq.rfl
      (sliceL2_smul_ae δ (sliceL2_sub_ae (coeFn_terminalPhiSliceL2 hcoeff (z.fst (Fin.last N)))
        (sliceL2_smul_ae ν (coeFn_sliceL2EuclMul (aesm_transpose hGm)
          (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (z.fst (Fin.last N)))))))
    have hae : (fun ω ↦ homotopyΦ ν G Φ (α₀ + δ) ω ((z.fst (Fin.last N) : Lp _ 2 P) ω) +
          ((p.snd.fst : Lp (Vec n) 2 P) ω)) =ᵐ[P]
        fun ω ↦ homotopyΦ ν G Φ α₀ ω ((z.fst (Fin.last N) : Lp (Vec n) 2 P) ω) +
          (((p + δ • q_pt).snd.fst : Lp (Vec n) 2 P) ω) := by
      filter_upwards [hη_ae, coeFn_sliceL2EuclMul hGm hGL (z.fst (Fin.last N))] with ω hη hG
      change _ = homotopyΦ ν G Φ α₀ ω ((z.fst (Fin.last N) : Lp (Vec n) 2 P) ω) +
        (((p.snd.fst + δ • q_pt.snd.fst : TerminalL2 ℱ P (Vec n)) : Lp (Vec n) 2 P) ω)
      rw [hη, hG, ← euclMul_mul, homotopyΦ_add]; module
    exact ⟨fun h ↦ h.trans hae, fun h ↦ h.trans hae.symm⟩
  have h3 : ∀ k : Fin N,
      (((z.fst k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        (homotopyB μ B C b (α₀ + δ) k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          ((p.snd.snd.snd.fst k : Lp (Vec n) 2 P) ω)) +
        w k ω • (homotopySigma μ B C σ (α₀ + δ) k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          ((p.snd.snd.snd.snd k : Lp (Vec n) 2 P) ω))) ↔
      (((z.fst k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        (homotopyB μ B C b α₀ k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          (((p + δ • q_pt).snd.snd.snd.fst k : Lp (Vec n) 2 P) ω)) +
        w k ω • (homotopySigma μ B C σ α₀ k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          (((p + δ • q_pt).snd.snd.snd.snd k : Lp (Vec n) 2 P) ω))) := fun k ↦ by
    let qS := sliceL2EuclMul (hBm k) (hBL k) (bsdeCondExp ℱ P z.snd k) +
      sliceL2EuclMul (hCm k) (hCL k) (bsdeCondCov ℱ P hw z.snd k)
    have hq_ae : ((qS : Lp (Vec m) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        euclMul (B k ω) ((bsdeCondExp ℱ P z.snd k : Lp _ 2 P) ω) +
          euclMul (C k ω) ((bsdeCondCov ℱ P hw z.snd k : Lp _ 2 P) ω) :=
      sliceL2_add_ae (coeFn_sliceL2EuclMul (hBm k) (hBL k) _)
        (coeFn_sliceL2EuclMul (hCm k) (hCL k) _)
    have hψ_ae := sliceL2_add_ae (u₁ := p.snd.snd.snd.fst k) (u₂ := δ • q_pt.snd.snd.snd.fst k)
      EventuallyEq.rfl (sliceL2_smul_ae δ (sliceL2_add_ae
        (coeFn_tripleLiftSliceL2 _ _ _ _ _ _ _ _)
        (sliceL2_smul_ae μ (coeFn_sliceL2EuclMul (aesm_transpose (hBm k))
          (memLp_top_transpose (hBm k) (hBL k)) qS))))
    have hγ_ae := sliceL2_add_ae (u₁ := p.snd.snd.snd.snd k) (u₂ := δ • q_pt.snd.snd.snd.snd k)
      EventuallyEq.rfl (sliceL2_smul_ae δ (sliceL2_add_ae
        (coeFn_tripleLiftSliceL2 _ _ _ _ _ _ _ _)
        (sliceL2_smul_ae μ (coeFn_sliceL2EuclMul (aesm_transpose (hCm k))
          (memLp_top_transpose (hCm k) (hCL k)) qS))))
    have hae : (fun ω ↦ (homotopyB μ B C b (α₀ + δ) k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          ((p.snd.snd.snd.fst k : Lp (Vec n) 2 P) ω)) +
        w k ω • (homotopySigma μ B C σ (α₀ + δ) k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          ((p.snd.snd.snd.snd k : Lp (Vec n) 2 P) ω))) =ᵐ[P]
        fun ω ↦ (homotopyB μ B C b α₀ k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          (((p + δ • q_pt).snd.snd.snd.fst k : Lp (Vec n) 2 P) ω)) +
        w k ω • (homotopySigma μ B C σ α₀ k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          (((p + δ • q_pt).snd.snd.snd.snd k : Lp (Vec n) 2 P) ω)) := by
      filter_upwards [hψ_ae, hγ_ae, hq_ae, coeFn_bsdeCondExp z.snd,
        coeFn_bsdeCondCov hw z.snd] with ω hψ hγ hq hy' hz'
      change _ = (homotopyB μ B C b α₀ k ω _ _ _ +
          (((p.snd.snd.snd.fst k + δ • q_pt.snd.snd.snd.fst k :
            SliceL2 ℱ P k.castSucc (Vec n)) : Lp _ 2 P) ω)) +
        w k ω • (homotopySigma μ B C σ α₀ k ω _ _ _ +
          (((p.snd.snd.snd.snd k + δ • q_pt.snd.snd.snd.snd k :
            SliceL2 ℱ P k.castSucc (Vec n)) : Lp _ 2 P) ω))
      rw [hψ, hγ, hq, ← hy', ← hz', homotopyB_add, homotopySigma_add]; module
    exact ⟨fun h ↦ h.trans hae, fun h ↦ h.trans hae.symm⟩
  have h4 : ∀ k : Fin N,
      (((z.snd k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        -(homotopyF ν A f (α₀ + δ) k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          ((p.snd.snd.fst k : Lp (Vec n) 2 P) ω))) ↔
      (((z.snd k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        -(homotopyF ν A f α₀ k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          (((p + δ • q_pt).snd.snd.fst k : Lp (Vec n) 2 P) ω))) := fun k ↦ by
    have hφ_ae := sliceL2_add_ae (u₁ := p.snd.snd.fst k) (u₂ := δ • q_pt.snd.snd.fst k)
      EventuallyEq.rfl (sliceL2_smul_ae δ (sliceL2_add_ae
        (coeFn_tripleLiftSliceL2 _ _ _ _ _ _ _ _)
        (sliceL2_smul_ae ν (coeFn_sliceL2EuclMul (aesm_transpose (hAm k))
          (memLp_top_transpose (hAm k) (hAL k))
          (sliceL2EuclMul (hAm k) (hAL k) (z.fst k.castSucc))))))
    have hae : (fun ω ↦ -(homotopyF ν A f (α₀ + δ) k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          ((p.snd.snd.fst k : Lp (Vec n) 2 P) ω))) =ᵐ[P]
        fun ω ↦ -(homotopyF ν A f α₀ k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
            (P[((z.snd k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
            (P[fun ω' ↦ w k ω' • (z.snd k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) +
          (((p + δ • q_pt).snd.snd.fst k : Lp (Vec n) 2 P) ω)) := by
      filter_upwards [hφ_ae, coeFn_sliceL2EuclMul (hAm k) (hAL k) (z.fst k.castSucc),
        coeFn_bsdeCondExp z.snd, coeFn_bsdeCondCov hw z.snd] with ω hφ hA hy' hz'
      change _ = -(homotopyF ν A f α₀ k ω _ _ _ +
        (((p.snd.snd.fst k + δ • q_pt.snd.snd.fst k :
          SliceL2 ℱ P k.castSucc (Vec n)) : Lp _ 2 P) ω))
      rw [hφ, hA, ← euclMul_mul, ← hy', ← hz', homotopyF_add]; module
    exact ⟨fun h ↦ h.trans hae, fun h ↦ h.trans hae.symm⟩
  rw [isPerturbedFBSDESolution_iff, isPerturbedFBSDESolution_iff, isFBSDESolution_iff,
    isFBSDESolution_iff]
  exact and_congr h1 (and_congr h2 (and_congr (forall_congr' h3) (forall_congr' h4)))

private lemma incr_forward_step_sq_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {k : Fin N} {g : Ω → Vec n → Vec n → Vec n → Vec n}
    (hg_meas : ∀ x y' z',
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ g ω x y' z') P)
    (hg_zero : MemLp (fun ω ↦ g ω 0 0 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))
    (μ CD CB CC : ℝ) {D B C : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hDm : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] D P) (hDL : MemLp D ∞ P)
    (hBm : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] B P) (hBL : MemLp B ∞ P)
    (hCm : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] C P) (hCL : MemLp C ∞ P)
    (hbD : ∀ᵐ ω ∂P, matrixFrobeniusNorm (D ω) ≤ CD)
    (hbB : ∀ᵐ ω ∂P, matrixFrobeniusNorm (B ω) ≤ CB)
    (hbC : ∀ᵐ ω ∂P, matrixFrobeniusNorm (C ω) ≤ CC)
    (z z_bar : CoupledPathL2 ℱ P n) :
    let u (q : CoupledPathL2 ℱ P n) : SliceL2 ℱ P k.castSucc (Vec n) :=
      tripleLiftSliceL2 g hg_meas hg_zero hL hg_lip
        (q.fst k.castSucc) (bsdeCondExp ℱ P q.snd k) (bsdeCondCov ℱ P hw q.snd k) +
      μ • sliceL2EuclMul (aesm_transpose hDm) (memLp_top_transpose hDm hDL)
        (sliceL2EuclMul hBm hBL (bsdeCondExp ℱ P q.snd k) +
          sliceL2EuclMul hCm hCL (bsdeCondCov ℱ P hw q.snd k))
    ‖u z - u z_bar‖ ^ 2 ≤
      3 * L ^ 2 * ‖(z - z_bar).fst k.castSucc‖ ^ 2 +
        (3 * (L + |μ| * CD * CB) ^ 2 + 3 * (L + |μ| * CD * CC) ^ 2) *
          ‖(z - z_bar).snd k.succ‖ ^ 2 := by
  intro u
  let dxk := (z - z_bar).fst k.castSucc
  let dy' := bsdeCondExp ℱ P (z - z_bar).snd k
  let dz' := bsdeCondCov ℱ P hw (z - z_bar).snd k
  have hsub := norm_sliceL2_sq_le_three (u z - u z_bar) dxk dy' dz'
    L (L + |μ| * CD * CB) (L + |μ| * CD * CC) ?_
  · have hce : ‖dy'‖ ^ 2 ≤ ‖(z - z_bar).snd k.succ‖ ^ 2 := by
      dsimp only [dy']; rw [bsdeCondExp_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_condExpStepL2_le ℱ P k _) 2
    have hcov : ‖dz'‖ ^ 2 ≤ ‖(z - z_bar).snd k.succ‖ ^ 2 := by
      dsimp only [dz']; rw [bsdeCondCov_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mdsCondCovStepL2_le ℱ P hw k _) 2
    calc ‖u z - u z_bar‖ ^ 2 ≤ 3 * L ^ 2 * ‖dxk‖ ^ 2 +
          3 * (L + |μ| * CD * CB) ^ 2 * ‖dy'‖ ^ 2 +
          3 * (L + |μ| * CD * CC) ^ 2 * ‖dz'‖ ^ 2 := hsub
      _ ≤ 3 * L ^ 2 * ‖dxk‖ ^ 2 + 3 * (L + |μ| * CD * CB) ^ 2 * ‖(z - z_bar).snd k.succ‖ ^ 2 +
          3 * (L + |μ| * CD * CC) ^ 2 * ‖(z - z_bar).snd k.succ‖ ^ 2 := by gcongr
      _ = _ := by ring
  · have hq := fun q : CoupledPathL2 ℱ P n ↦ sliceL2_add_ae
      (coeFn_sliceL2EuclMul hBm hBL (bsdeCondExp ℱ P q.snd k))
      (coeFn_sliceL2EuclMul hCm hCL (bsdeCondCov ℱ P hw q.snd k))
    have hu := fun q : CoupledPathL2 ℱ P n ↦ sliceL2_add_ae
      (coeFn_tripleLiftSliceL2 g hg_meas hg_zero hL hg_lip
        (q.fst k.castSucc) (bsdeCondExp ℱ P q.snd k) (bsdeCondCov ℱ P hw q.snd k))
      (sliceL2_smul_ae μ (coeFn_sliceL2EuclMul (aesm_transpose hDm)
        (memLp_top_transpose hDm hDL)
        (sliceL2EuclMul hBm hBL (bsdeCondExp ℱ P q.snd k) +
          sliceL2EuclMul hCm hCL (bsdeCondCov ℱ P hw q.snd k))))
    have hdx_ae : ((dxk : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        (z.fst k.castSucc : Lp _ 2 P) ω - (z_bar.fst k.castSucc : Lp _ 2 P) ω :=
      sliceL2_sub_ae (u₁ := z.fst k.castSucc) (u₂ := z_bar.fst k.castSucc)
        EventuallyEq.rfl EventuallyEq.rfl
    filter_upwards [sliceL2_sub_ae (hu z) (hu z_bar), hq z, hq z_bar, hg_lip, hbD, hbB, hbC,
      hdx_ae, coeFn_bsdeCondExp_sub z.snd z_bar.snd k,
      coeFn_bsdeCondCov_sub hw z.snd z_bar.snd k]
      with ω hsub hqz hqzb hlip hDω hBω hCω hdx hdy hdz
    rw [hsub, hqz, hqzb]
    let θ₁ : Tri n := ((z.fst k.castSucc : Lp _ 2 P) ω,
      (bsdeCondExp ℱ P z.snd k : Lp _ 2 P) ω, (bsdeCondCov ℱ P hw z.snd k : Lp _ 2 P) ω)
    let θ₂ : Tri n := ((z_bar.fst k.castSucc : Lp _ 2 P) ω,
      (bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω,
      (bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω)
    have htri : tripleNorm (θ₁ - θ₂) ≤ ‖(dxk : Lp (Vec n) 2 P) ω‖ +
        ‖(dy' : Lp (Vec n) 2 P) ω‖ + ‖(dz' : Lp (Vec n) 2 P) ω‖ := by
      refine (tripleNorm_le_add_norm _).trans_eq ?_
      simp only [θ₁, θ₂, Prod.fst_sub, Prod.snd_sub, dy', dz', WithLp.sub_snd, hdx, hdy, hdz]
    have hg_bd := (hlip θ₁ θ₂).trans (mul_le_mul_of_nonneg_left htri hL)
    have hq_diff : μ • euclMul (D ω)ᵀ (euclMul (B ω) ((bsdeCondExp ℱ P z.snd k : Lp _ 2 P) ω) +
          euclMul (C ω) ((bsdeCondCov ℱ P hw z.snd k : Lp _ 2 P) ω)) -
        μ • euclMul (D ω)ᵀ (euclMul (B ω) ((bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω) +
          euclMul (C ω) ((bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω)) =
        μ • (euclMul (D ω)ᵀ (euclMul (B ω) ((dy' : Lp _ 2 P) ω)) +
          euclMul (D ω)ᵀ (euclMul (C ω) ((dz' : Lp _ 2 P) ω))) := by
      simp only [dy', dz', WithLp.sub_snd, hdy, hdz, euclMul_sub_right, euclMul_add_right]
      module
    have hq_bd : ‖μ • (euclMul (D ω)ᵀ (euclMul (B ω) ((dy' : Lp _ 2 P) ω)) +
          euclMul (D ω)ᵀ (euclMul (C ω) ((dz' : Lp _ 2 P) ω)))‖ ≤
        |μ| * CD * CB * ‖(dy' : Lp (Vec n) 2 P) ω‖ +
          |μ| * CD * CC * ‖(dz' : Lp (Vec n) 2 P) ω‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hb1 := (norm_euclMul_transpose_le (D ω) (euclMul (B ω) ((dy' : Lp _ 2 P) ω))).trans
        (mul_le_mul hDω ((norm_euclMul_le (B ω) _).trans
          (mul_le_mul_of_nonneg_right hBω (norm_nonneg _))) (norm_nonneg _)
          ((matrixFrobeniusNorm_nonneg _).trans hDω))
      have hb2 := (norm_euclMul_transpose_le (D ω) (euclMul (C ω) ((dz' : Lp _ 2 P) ω))).trans
        (mul_le_mul hDω ((norm_euclMul_le (C ω) _).trans
          (mul_le_mul_of_nonneg_right hCω (norm_nonneg _))) (norm_nonneg _)
          ((matrixFrobeniusNorm_nonneg _).trans hDω))
      have := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hb1 hb2)) (abs_nonneg μ)
      linarith
    have heq : (g ω θ₁.1 θ₁.2.1 θ₁.2.2 + μ • euclMul (D ω)ᵀ
          (euclMul (B ω) ((bsdeCondExp ℱ P z.snd k : Lp _ 2 P) ω) +
            euclMul (C ω) ((bsdeCondCov ℱ P hw z.snd k : Lp _ 2 P) ω))) -
        (g ω θ₂.1 θ₂.2.1 θ₂.2.2 + μ • euclMul (D ω)ᵀ
          (euclMul (B ω) ((bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω) +
            euclMul (C ω) ((bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω))) =
        (g ω θ₁.1 θ₁.2.1 θ₁.2.2 - g ω θ₂.1 θ₂.2.1 θ₂.2.2) +
          μ • (euclMul (D ω)ᵀ (euclMul (B ω) ((dy' : Lp _ 2 P) ω)) +
            euclMul (D ω)ᵀ (euclMul (C ω) ((dz' : Lp _ 2 P) ω))) := by
      rw [← hq_diff]; abel
    have hrew := (congrArg norm heq).le.trans ((norm_add_le _ _).trans (add_le_add hg_bd hq_bd))
    dsimp only [θ₁, θ₂] at hrew; linarith

private lemma norm_incrMap_fst_sq_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (μ ν : ℝ)
    (M : Matrix (Fin m_bar) (Fin n) ℝ) {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P) (z z_bar : CoupledPathL2 ℱ P n) :
    let q := incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL
    ‖(q z - q z_bar).fst‖ ^ 2 ≤
      (L + |μ| * matrixFrobeniusNorm M ^ 2) ^ 2 * ‖z - z_bar‖ ^ 2 := by
  intro q
  have hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  let KM := matrixFrobeniusNorm M; have hKM : 0 ≤ KM := matrixFrobeniusNorm_nonneg M
  let dy := z.snd - z_bar.snd
  have hq0 : ∀ p0 : CoupledPathL2 ℱ P n, (q p0).fst =
      Λ (sliceZeroIso ℱ P (p0.snd 0)) + μ • euclMul (Mᵀ * M) (sliceZeroIso ℱ P (p0.snd 0)) :=
    fun _ ↦ rfl
  have hdiff : (q z - q z_bar).fst =
      (Λ (sliceZeroIso ℱ P (z.snd 0)) - Λ (sliceZeroIso ℱ P (z_bar.snd 0))) +
        μ • euclMul (Mᵀ * M) (sliceZeroIso ℱ P (dy 0)) := by
    rw [WithLp.sub_fst, hq0 z, hq0 z_bar, show dy 0 = z.snd 0 - z_bar.snd 0 from rfl,
      map_sub, euclMul_sub_right, smul_sub]; abel
  have hnorm : ‖(q z - q z_bar).fst‖ ≤ (L + |μ| * KM ^ 2) * ‖dy 0‖ := by
    rw [hdiff]
    have h1 := hc.2.2.2.2.2.1 (sliceZeroIso ℱ P (z.snd 0)) (sliceZeroIso ℱ P (z_bar.snd 0))
    rw [← map_sub, LinearIsometryEquiv.norm_map] at h1
    change _ ≤ L * ‖dy 0‖ at h1
    have h2 : ‖μ • euclMul (Mᵀ * M) (sliceZeroIso ℱ P (dy 0))‖ ≤ |μ| * KM ^ 2 * ‖dy 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, euclMul_mul]
      have hM1 : ‖euclMul Mᵀ (euclMul M (sliceZeroIso ℱ P (dy 0)))‖ ≤ KM * (KM * ‖dy 0‖) :=
        (norm_euclMul_transpose_le M _).trans <| mul_le_mul_of_nonneg_left
          ((norm_euclMul_le M _).trans_eq (by rw [LinearIsometryEquiv.norm_map])) hKM
      exact (mul_le_mul_of_nonneg_left hM1 (abs_nonneg μ)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hdy0 : ‖dy 0‖ ^ 2 ≤ ‖z - z_bar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (z - z_bar), WithLp.sub_snd, norm_adaptedPathL2_sq dy]
    exact le_add_of_nonneg_of_le (sq_nonneg _)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖dy j‖) (Finset.mem_univ 0))
  exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
    (mul_pow (L + |μ| * KM ^ 2) ‖dy 0‖ 2)).trans (mul_le_mul_of_nonneg_left hdy0 (sq_nonneg _))

private lemma norm_incrMap_eta_sq_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (μ ν : ℝ)
    (M : Matrix (Fin m_bar) (Fin n) ℝ) {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P) {CG : ℝ}
    (hbG : ∀ᵐ ω ∂P, matrixFrobeniusNorm (G ω) ≤ CG) (z z_bar : CoupledPathL2 ℱ P n) :
    let q := incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL
    ‖(q z - q z_bar).snd.fst‖ ^ 2 ≤ (L + |ν| * CG ^ 2) ^ 2 * ‖z - z_bar‖ ^ 2 := by
  intro q
  have hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  let dx := z.fst - z_bar.fst
  let qη (p0 : CoupledPathL2 ℱ P n) : TerminalL2 ℱ P (Vec n) :=
    terminalPhiSliceL2 hcoeff (p0.fst (Fin.last N)) -
      ν • sliceL2EuclMul (aesm_transpose hGm) (memLp_top_transpose hGm hGL)
        (sliceL2EuclMul hGm hGL (p0.fst (Fin.last N)))
  have hq_eq : (q z - q z_bar).snd.fst = qη z - qη z_bar := rfl
  rw [hq_eq]
  have h1 : ‖qη z - qη z_bar‖ ^ 2 ≤ (L + |ν| * CG ^ 2) ^ 2 * ‖dx (Fin.last N)‖ ^ 2 := by
    rw [norm_sliceL2_sq (qη z - qη z_bar), norm_sliceL2_sq (dx (Fin.last N)), ← integral_const_mul]
    refine integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp _)).const_mul _) ?_
    have hae := fun p0 : CoupledPathL2 ℱ P n ↦ sliceL2_sub_ae
      (coeFn_terminalPhiSliceL2 hcoeff (p0.fst (Fin.last N)))
      (sliceL2_smul_ae ν (coeFn_sliceL2EuclMul (aesm_transpose hGm)
        (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (p0.fst (Fin.last N)))))
    have hdxN : ((dx (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        (z.fst (Fin.last N) : Lp _ 2 P) ω - (z_bar.fst (Fin.last N) : Lp _ 2 P) ω :=
      sliceL2_sub_ae (u₁ := z.fst (Fin.last N)) (u₂ := z_bar.fst (Fin.last N))
        EventuallyEq.rfl EventuallyEq.rfl
    filter_upwards [sliceL2_sub_ae (hae z) (hae z_bar),
      coeFn_sliceL2EuclMul hGm hGL (z.fst (Fin.last N)),
      coeFn_sliceL2EuclMul hGm hGL (z_bar.fst (Fin.last N)),
      hc.2.2.2.2.2.2.1, hbG, hdxN] with ω hsub hGz hGzb hΦL hGω hdxNω
    have hdiff : (Φ ω ((z.fst (Fin.last N) : Lp _ 2 P) ω) -
          ν • euclMul (G ω)ᵀ (euclMul (G ω) ((z.fst (Fin.last N) : Lp _ 2 P) ω))) -
        (Φ ω ((z_bar.fst (Fin.last N) : Lp _ 2 P) ω) -
          ν • euclMul (G ω)ᵀ (euclMul (G ω) ((z_bar.fst (Fin.last N) : Lp _ 2 P) ω))) =
        (Φ ω ((z.fst (Fin.last N) : Lp _ 2 P) ω) -
          Φ ω ((z_bar.fst (Fin.last N) : Lp _ 2 P) ω)) -
        ν • euclMul (G ω)ᵀ (euclMul (G ω) ((dx (Fin.last N) : Lp _ 2 P) ω)) := by
      rw [hdxNω, euclMul_sub_right, euclMul_sub_right]; module
    rw [← hGz, ← hGzb] at hdiff
    have hΦ := (hΦL ((z.fst (Fin.last N) : Lp _ 2 P) ω)
      ((z_bar.fst (Fin.last N) : Lp _ 2 P) ω)).trans_eq (by rw [← hdxNω])
    have hG2 : ‖ν • euclMul (G ω)ᵀ (euclMul (G ω) ((dx (Fin.last N) : Lp _ 2 P) ω))‖ ≤
        |ν| * CG ^ 2 * ‖((dx (Fin.last N) : TerminalL2 ℱ P (Vec n)) : Lp (Vec n) 2 P) ω‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hM : ‖euclMul (G ω)ᵀ (euclMul (G ω) ((dx (Fin.last N) : Lp (Vec n) 2 P) ω))‖ ≤
          CG * (CG * ‖(dx (Fin.last N) : Lp (Vec n) 2 P) ω‖) :=
        (norm_euclMul_transpose_le (G ω)
          (euclMul (G ω) ((dx (Fin.last N) : Lp (Vec n) 2 P) ω))).trans
          (mul_le_mul hGω ((norm_euclMul_le (G ω) ((dx (Fin.last N) : Lp (Vec n) 2 P) ω)).trans
            (mul_le_mul_of_nonneg_right hGω (norm_nonneg _)))
            (norm_nonneg _) ((matrixFrobeniusNorm_nonneg _).trans hGω))
      exact (mul_le_mul_of_nonneg_left hM (abs_nonneg ν)).trans_eq (by ring)
    have hpt : ‖((qη z - qη z_bar : TerminalL2 ℱ P (Vec n)) : Lp (Vec n) 2 P) ω‖ ≤
        (L + |ν| * CG ^ 2) * ‖(dx (Fin.last N) : Lp (Vec n) 2 P) ω‖ := by
      rw [hsub, hdiff]
      exact ((norm_sub_le _ _).trans (add_le_add hΦ hG2)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (mul_pow _ _ 2)
  have h2 : ‖dx (Fin.last N)‖ ^ 2 ≤ ‖z - z_bar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (z - z_bar), WithLp.sub_fst, norm_adaptedPathL2_sq dx]
    exact le_add_of_le_of_nonneg
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖dx j‖) (Finset.mem_univ (Fin.last N)))
      (sq_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

private lemma norm_incrMap_phi_sq_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (μ ν : ℝ)
    (M : Matrix (Fin m_bar) (Fin n) ℝ) {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P) {CA : ℝ}
    (hbA : ∀ k : Fin N, ∀ᵐ ω ∂P, matrixFrobeniusNorm (A k ω) ≤ CA)
    (z z_bar : CoupledPathL2 ℱ P n) :
    let q := incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL
    ‖(q z - q z_bar).snd.snd.fst‖ ^ 2 ≤
      max (3 * (L + |ν| * CA ^ 2) ^ 2) (6 * L ^ 2) * ‖z - z_bar‖ ^ 2 := by
  intro q
  have hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  let dx := z.fst - z_bar.fst; let dy := z.snd - z_bar.snd
  let cφ := max (3 * (L + |ν| * CA ^ 2) ^ 2) (6 * L ^ 2)
  let qφ (p0 : CoupledPathL2 ℱ P n) (k : Fin N) : SliceL2 ℱ P k.castSucc (Vec n) :=
    tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1) (hc.2.2.2.2.1 k).1 hc.1.le
        ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
        (p0.fst k.castSucc) (bsdeCondExp ℱ P p0.snd k) (bsdeCondCov ℱ P hw p0.snd k) +
      ν • sliceL2EuclMul (aesm_transpose (hAm k)) (memLp_top_transpose (hAm k) (hAL k))
        (sliceL2EuclMul (hAm k) (hAL k) (p0.fst k.castSucc))
  have hq_eq : ∀ k : Fin N, (q z - q z_bar).snd.snd.fst k = qφ z k - qφ z_bar k := fun _ ↦ rfl
  rw [norm_adaptedStepL2_sq]
  have hstep : ∀ k : Fin N, ‖qφ z k - qφ z_bar k‖ ^ 2 ≤
      3 * (L + |ν| * CA ^ 2) ^ 2 * ‖dx k.castSucc‖ ^ 2 + 6 * L ^ 2 * ‖dy k.succ‖ ^ 2 :=
    fun k ↦ by
      let dy' := bsdeCondExp ℱ P (z - z_bar).snd k
      let dz' := bsdeCondCov ℱ P hw (z - z_bar).snd k
      have hce : ‖dy'‖ ^ 2 ≤ ‖dy k.succ‖ ^ 2 := by
        dsimp only [dy']; rw [bsdeCondExp_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_condExpStepL2_le ℱ P k _) 2
      have hcov : ‖dz'‖ ^ 2 ≤ ‖dy k.succ‖ ^ 2 := by
        dsimp only [dz']; rw [bsdeCondCov_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mdsCondCovStepL2_le ℱ P hw k _) 2
      have h3 := norm_sliceL2_sq_le_three (qφ z k - qφ z_bar k)
        (dx k.castSucc) dy' dz' (L + |ν| * CA ^ 2) L L ?_
      · calc ‖qφ z k - qφ z_bar k‖ ^ 2 ≤
            3 * (L + |ν| * CA ^ 2) ^ 2 * ‖dx k.castSucc‖ ^ 2 +
              3 * L ^ 2 * ‖dy'‖ ^ 2 + 3 * L ^ 2 * ‖dz'‖ ^ 2 := h3
          _ ≤ 3 * (L + |ν| * CA ^ 2) ^ 2 * ‖dx k.castSucc‖ ^ 2 +
              3 * L ^ 2 * ‖dy k.succ‖ ^ 2 + 3 * L ^ 2 * ‖dy k.succ‖ ^ 2 := by gcongr
          _ = _ := by ring
      · have hae := fun p0 : CoupledPathL2 ℱ P n ↦ sliceL2_add_ae
          (coeFn_tripleLiftSliceL2 (f k) (fun a c d ↦ (hc.2.2.2.1 k a c d).1)
            (hc.2.2.2.2.1 k).1 hc.1.le
            ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1)
            (p0.fst k.castSucc) (bsdeCondExp ℱ P p0.snd k) (bsdeCondCov ℱ P hw p0.snd k))
          (sliceL2_smul_ae ν (coeFn_sliceL2EuclMul (aesm_transpose (hAm k))
            (memLp_top_transpose (hAm k) (hAL k))
            (sliceL2EuclMul (hAm k) (hAL k) (p0.fst k.castSucc))))
        have hdxk : ((dx k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
            (z.fst k.castSucc : Lp _ 2 P) ω - (z_bar.fst k.castSucc : Lp _ 2 P) ω :=
          sliceL2_sub_ae (u₁ := z.fst k.castSucc) (u₂ := z_bar.fst k.castSucc)
            EventuallyEq.rfl EventuallyEq.rfl
        filter_upwards [sliceL2_sub_ae (hae z) (hae z_bar),
          coeFn_sliceL2EuclMul (hAm k) (hAL k) (z.fst k.castSucc),
          coeFn_sliceL2EuclMul (hAm k) (hAL k) (z_bar.fst k.castSucc),
          hc.2.2.2.2.2.2.2 k, hbA k, hdxk,
          coeFn_bsdeCondExp_sub z.snd z_bar.snd k,
          coeFn_bsdeCondCov_sub hw z.snd z_bar.snd k]
          with ω hsub hAz hAzb hlip hAω hdxω hdyω hdzω
        rw [hsub]
        let θ₁ : Tri n := ((z.fst k.castSucc : Lp _ 2 P) ω,
          (bsdeCondExp ℱ P z.snd k : Lp _ 2 P) ω, (bsdeCondCov ℱ P hw z.snd k : Lp _ 2 P) ω)
        let θ₂ : Tri n := ((z_bar.fst k.castSucc : Lp _ 2 P) ω,
          (bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω,
          (bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω)
        have htri : tripleNorm (θ₁ - θ₂) ≤ ‖(dx k.castSucc : Lp (Vec n) 2 P) ω‖ +
            ‖(dy' : Lp (Vec n) 2 P) ω‖ + ‖(dz' : Lp (Vec n) 2 P) ω‖ := by
          refine (tripleNorm_le_add_norm _).trans_eq ?_
          simp only [θ₁, θ₂, Prod.fst_sub, Prod.snd_sub, dy', dz', WithLp.sub_snd,
            hdxω, hdyω, hdzω]
        have hf_bd := ((hlip θ₁ θ₂).1).trans (mul_le_mul_of_nonneg_left htri hc.1.le)
        have hA_diff : ν • euclMul (A k ω)ᵀ (euclMul (A k ω) ((z.fst k.castSucc : Lp _ 2 P) ω)) -
            ν • euclMul (A k ω)ᵀ (euclMul (A k ω) ((z_bar.fst k.castSucc : Lp _ 2 P) ω)) =
            ν • euclMul (A k ω)ᵀ (euclMul (A k ω) ((dx k.castSucc : Lp (Vec n) 2 P) ω)) := by
          rw [hdxω, euclMul_sub_right, euclMul_sub_right]; module
        have hA_bd : ‖ν • euclMul (A k ω)ᵀ
            (euclMul (A k ω) ((dx k.castSucc : Lp (Vec n) 2 P) ω))‖ ≤
            |ν| * CA ^ 2 * ‖(dx k.castSucc : Lp (Vec n) 2 P) ω‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hM : ‖euclMul (A k ω)ᵀ
              (euclMul (A k ω) ((dx k.castSucc : Lp (Vec n) 2 P) ω))‖ ≤
              CA * (CA * ‖(dx k.castSucc : Lp (Vec n) 2 P) ω‖) :=
            (norm_euclMul_transpose_le (A k ω)
              (euclMul (A k ω) ((dx k.castSucc : Lp (Vec n) 2 P) ω))).trans
              (mul_le_mul hAω ((norm_euclMul_le (A k ω) ((dx k.castSucc : Lp (Vec n) 2 P) ω)).trans
                (mul_le_mul_of_nonneg_right hAω (norm_nonneg _)))
                (norm_nonneg _) ((matrixFrobeniusNorm_nonneg _).trans hAω))
          exact (mul_le_mul_of_nonneg_left hM (abs_nonneg ν)).trans_eq (by ring)
        have heq : (f k ω θ₁.1 θ₁.2.1 θ₁.2.2 + ν • euclMul (A k ω)ᵀ
              (euclMul (A k ω) ((z.fst k.castSucc : Lp (Vec n) 2 P) ω))) -
            (f k ω θ₂.1 θ₂.2.1 θ₂.2.2 + ν • euclMul (A k ω)ᵀ
              (euclMul (A k ω) ((z_bar.fst k.castSucc : Lp (Vec n) 2 P) ω))) =
            (f k ω θ₁.1 θ₁.2.1 θ₁.2.2 - f k ω θ₂.1 θ₂.2.1 θ₂.2.2) +
              ν • euclMul (A k ω)ᵀ (euclMul (A k ω) ((dx k.castSucc : Lp (Vec n) 2 P) ω)) := by
          rw [← hA_diff]; abel
        rw [hAz, hAzb]
        have hrew := (congrArg norm heq).le.trans
          ((norm_add_le _ _).trans (add_le_add hf_bd hA_bd))
        linarith
  have hsum : ∑ k : Fin N, ‖(q z - q z_bar).snd.snd.fst k‖ ^ 2 ≤
      3 * (L + |ν| * CA ^ 2) ^ 2 * ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 +
        6 * L ^ 2 * ∑ k : Fin N, ‖dy k.succ‖ ^ 2 := by
    refine (Finset.sum_le_sum fun k _ ↦
      (congrArg (fun v ↦ ‖v‖ ^ 2) (hq_eq k)).trans_le (hstep k)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdx_le : ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 ≤ ‖dx‖ ^ 2 := by
    rw [← dx_castSucc_sq_eq dx]; linarith [sq_nonneg ‖dx (Fin.last N)‖]
  have hdy_le : ∑ k : Fin N, ‖dy k.succ‖ ^ 2 ≤ ‖dy‖ ^ 2 := by
    rw [← dy_succ_sq_eq dy]; linarith [sq_nonneg ‖dy 0‖]
  calc ∑ k : Fin N, ‖(q z - q z_bar).snd.snd.fst k‖ ^ 2 ≤
        3 * (L + |ν| * CA ^ 2) ^ 2 * ‖dx‖ ^ 2 + 6 * L ^ 2 * ‖dy‖ ^ 2 :=
          hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hdx_le (by positivity))
            (mul_le_mul_of_nonneg_left hdy_le (by positivity)))
    _ ≤ cφ * ‖dx‖ ^ 2 + cφ * ‖dy‖ ^ 2 := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = cφ * ‖z - z_bar‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2 (z - z_bar), WithLp.sub_fst, WithLp.sub_snd]
          change cφ * ‖dx‖ ^ 2 + cφ * ‖dy‖ ^ 2 = cφ * (‖dx‖ ^ 2 + ‖dy‖ ^ 2); ring

private lemma norm_incrMap_sub_sq_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (μ ν : ℝ)
    (M : Matrix (Fin m_bar) (Fin n) ℝ) {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P) {CG CA CB CC : ℝ}
    (hbG : ∀ᵐ ω ∂P, matrixFrobeniusNorm (G ω) ≤ CG)
    (hbA : ∀ k : Fin N, ∀ᵐ ω ∂P, matrixFrobeniusNorm (A k ω) ≤ CA)
    (hbB : ∀ k : Fin N, ∀ᵐ ω ∂P, matrixFrobeniusNorm (B k ω) ≤ CB)
    (hbC : ∀ k : Fin N, ∀ᵐ ω ∂P, matrixFrobeniusNorm (C k ω) ≤ CC) :
    ∃ CI > 0, ∀ z z_bar : CoupledPathL2 ℱ P n,
      ‖incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL z -
          incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL z_bar‖ ^ 2 ≤
        CI * ‖z - z_bar‖ ^ 2 := by
  have hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  let KM := matrixFrobeniusNorm M
  let cξ := (L + |μ| * KM ^ 2) ^ 2; let cη := (L + |ν| * CG ^ 2) ^ 2
  let cφ := max (3 * (L + |ν| * CA ^ 2) ^ 2) (6 * L ^ 2)
  let cψ := max (3 * L ^ 2) (3 * (L + |μ| * CB ^ 2) ^ 2 + 3 * (L + |μ| * CB * CC) ^ 2)
  let cγ := max (3 * L ^ 2) (3 * (L + |μ| * CC * CB) ^ 2 + 3 * (L + |μ| * CC ^ 2) ^ 2)
  refine ⟨cξ + cη + cφ + cψ + cγ + 1, by positivity, fun z z_bar ↦ ?_⟩
  let q := incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL
  let dx := z.fst - z_bar.fst; let dy := z.snd - z_bar.snd
  have hξ := norm_incrMap_fst_sq_le hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL z z_bar
  have hη := norm_incrMap_eta_sq_le hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL hbG z z_bar
  have hφ := norm_incrMap_phi_sq_le hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL hbA z z_bar
  have hdx_le : ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 ≤ ‖dx‖ ^ 2 := by
    rw [← dx_castSucc_sq_eq dx]; linarith [sq_nonneg ‖dx (Fin.last N)‖]
  have hdy_le : ∑ k : Fin N, ‖dy k.succ‖ ^ 2 ≤ ‖dy‖ ^ 2 := by
    rw [← dy_succ_sq_eq dy]; linarith [sq_nonneg ‖dy 0‖]
  have hψ : ‖(q z - q z_bar).snd.snd.snd.fst‖ ^ 2 ≤ cψ * ‖z - z_bar‖ ^ 2 := by
    rw [norm_adaptedStepL2_sq]
    let qψ (p0 : CoupledPathL2 ℱ P n) (k : Fin N) : SliceL2 ℱ P k.castSucc (Vec n) :=
      tripleLiftSliceL2 (b k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1) (hc.2.2.2.2.1 k).2.1
          hc.1.le ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
          (p0.fst k.castSucc) (bsdeCondExp ℱ P p0.snd k) (bsdeCondCov ℱ P hw p0.snd k) +
        μ • sliceL2EuclMul (aesm_transpose (hBm k)) (memLp_top_transpose (hBm k) (hBL k))
          (sliceL2EuclMul (hBm k) (hBL k) (bsdeCondExp ℱ P p0.snd k) +
            sliceL2EuclMul (hCm k) (hCL k) (bsdeCondCov ℱ P hw p0.snd k))
    have hq_eq : ∀ k : Fin N, (q z - q z_bar).snd.snd.snd.fst k = qψ z k - qψ z_bar k :=
      fun _ ↦ rfl
    have hsum : ∑ k : Fin N, ‖(q z - q z_bar).snd.snd.snd.fst k‖ ^ 2 ≤
        3 * L ^ 2 * ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 +
          (3 * (L + |μ| * CB ^ 2) ^ 2 + 3 * (L + |μ| * CB * CC) ^ 2) *
            ∑ k : Fin N, ‖dy k.succ‖ ^ 2 := by
      refine (Finset.sum_le_sum fun k _ ↦
        (congrArg (fun v ↦ ‖v‖ ^ 2) (hq_eq k)).trans_le (incr_forward_step_sq_le hw (k := k)
          (fun a c d ↦ (hc.2.2.2.1 k a c d).2.1) (hc.2.2.2.2.1 k).2.1 hc.1.le
          ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1) μ CB CB CC
          (hBm k) (hBL k) (hBm k) (hBL k) (hCm k) (hCL k) (hbB k) (hbB k) (hbC k)
          z z_bar)).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, WithLp.sub_fst, WithLp.sub_snd]
      rw [mul_assoc |μ| CB CB, ← sq CB]
    calc ∑ k : Fin N, ‖(q z - q z_bar).snd.snd.snd.fst k‖ ^ 2 ≤ 3 * L ^ 2 * ‖dx‖ ^ 2 +
          (3 * (L + |μ| * CB ^ 2) ^ 2 + 3 * (L + |μ| * CB * CC) ^ 2) * ‖dy‖ ^ 2 :=
            hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hdx_le (by positivity))
              (mul_le_mul_of_nonneg_left hdy_le (by positivity)))
      _ ≤ cψ * ‖dx‖ ^ 2 + cψ * ‖dy‖ ^ 2 := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = cψ * ‖z - z_bar‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2 (z - z_bar), WithLp.sub_fst, WithLp.sub_snd]
            change cψ * ‖dx‖ ^ 2 + cψ * ‖dy‖ ^ 2 = cψ * (‖dx‖ ^ 2 + ‖dy‖ ^ 2); ring
  have hγ : ‖(q z - q z_bar).snd.snd.snd.snd‖ ^ 2 ≤ cγ * ‖z - z_bar‖ ^ 2 := by
    rw [norm_adaptedStepL2_sq]
    let qγ (p0 : CoupledPathL2 ℱ P n) (k : Fin N) : SliceL2 ℱ P k.castSucc (Vec n) :=
      tripleLiftSliceL2 (σ k) (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2) (hc.2.2.2.2.1 k).2.2
          hc.1.le ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
          (p0.fst k.castSucc) (bsdeCondExp ℱ P p0.snd k) (bsdeCondCov ℱ P hw p0.snd k) +
        μ • sliceL2EuclMul (aesm_transpose (hCm k)) (memLp_top_transpose (hCm k) (hCL k))
          (sliceL2EuclMul (hBm k) (hBL k) (bsdeCondExp ℱ P p0.snd k) +
            sliceL2EuclMul (hCm k) (hCL k) (bsdeCondCov ℱ P hw p0.snd k))
    have hq_eq : ∀ k : Fin N, (q z - q z_bar).snd.snd.snd.snd k = qγ z k - qγ z_bar k :=
      fun _ ↦ rfl
    have hsum : ∑ k : Fin N, ‖(q z - q z_bar).snd.snd.snd.snd k‖ ^ 2 ≤
        3 * L ^ 2 * ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 +
          (3 * (L + |μ| * CC * CB) ^ 2 + 3 * (L + |μ| * CC ^ 2) ^ 2) *
            ∑ k : Fin N, ‖dy k.succ‖ ^ 2 := by
      refine (Finset.sum_le_sum fun k _ ↦
        (congrArg (fun v ↦ ‖v‖ ^ 2) (hq_eq k)).trans_le (incr_forward_step_sq_le hw (k := k)
          (fun a c d ↦ (hc.2.2.2.1 k a c d).2.2) (hc.2.2.2.2.1 k).2.2 hc.1.le
          ((hc.2.2.2.2.2.2.2 k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2) μ CC CB CC
          (hCm k) (hCL k) (hBm k) (hBL k) (hCm k) (hCL k) (hbC k) (hbB k) (hbC k)
          z z_bar)).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, WithLp.sub_fst, WithLp.sub_snd]
      rw [mul_assoc |μ| CC CC, ← sq CC]
    calc ∑ k : Fin N, ‖(q z - q z_bar).snd.snd.snd.snd k‖ ^ 2 ≤ 3 * L ^ 2 * ‖dx‖ ^ 2 +
          (3 * (L + |μ| * CC * CB) ^ 2 + 3 * (L + |μ| * CC ^ 2) ^ 2) * ‖dy‖ ^ 2 :=
            hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hdx_le (by positivity))
              (mul_le_mul_of_nonneg_left hdy_le (by positivity)))
      _ ≤ cγ * ‖dx‖ ^ 2 + cγ * ‖dy‖ ^ 2 := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = cγ * ‖z - z_bar‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2 (z - z_bar), WithLp.sub_fst, WithLp.sub_snd]
            change cγ * ‖dx‖ ^ 2 + cγ * ‖dy‖ ^ 2 = cγ * (‖dx‖ ^ 2 + ‖dy‖ ^ 2); ring
  have hnorm_p : ‖q z - q z_bar‖ ^ 2 =
      ‖(q z - q z_bar).fst‖ ^ 2 + ‖(q z - q z_bar).snd.fst‖ ^ 2 +
        ‖(q z - q z_bar).snd.snd.fst‖ ^ 2 + ‖(q z - q z_bar).snd.snd.snd.fst‖ ^ 2 +
        ‖(q z - q z_bar).snd.snd.snd.snd‖ ^ 2 := by
    rw [norm_perturbationSpace_sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    ring
  rw [hnorm_p]; linarith [sq_nonneg ‖z - z_bar‖]

/-- Continuation step lemma (`lem:3.3`): there exists an absolute step length `δ₀ > 0`
(independent of `α₀ ∈ [0, 1)`, `δ`, and perturbation data) advancing unique solvability of the
perturbed homotopy FBS$\Delta$E (`eq:3.8`) from `α₀` to `α₀ + δ ≤ 1`. -/
theorem existsUnique_perturbedFBSDESolution_step [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    ∃ δ₀ > 0, ∀ α₀ ∈ Set.Ico (0 : ℝ) 1,
      (∀ p : PerturbationSpace ℱ P n, ∃! z : CoupledPathL2 ℱ P n,
        IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α₀ p z.fst z.snd) →
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, α₀ + δ ≤ 1 →
      ∀ p : PerturbationSpace ℱ P n, ∃! z : CoupledPathL2 ℱ P n,
        IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C (α₀ + δ) p z.fst z.snd := by
  have hdm' := hdm; rw [isDominationMonotone_iff] at hdm'
  rcases hdm' with ⟨hG, hA, hB, hC, _⟩
  obtain ⟨CG, _, hbG⟩ := exists_ae_frobeniusNorm_le_of_terminal hG
  obtain ⟨CA, _, hbA⟩ := exists_ae_frobeniusNorm_le_of_adapted hA
  obtain ⟨CB, _, hbB⟩ := exists_ae_frobeniusNorm_le_of_adapted hB
  obtain ⟨CC, _, hbC⟩ := exists_ae_frobeniusNorm_le_of_adapted hC
  have hG' := (isTerminalEssBounded_iff ℱ P G).mp hG
  have hA' := (isAdaptedEssBounded_iff ℱ P A).mp hA
  have hB' := (isAdaptedEssBounded_iff ℱ P B).mp hB
  have hC' := (isAdaptedEssBounded_iff ℱ P C).mp hC
  have hGm := hG'.1; have hGL := hG'.2
  have hAm := fun k ↦ (hA' k).1; have hAL := fun k ↦ (hA' k).2
  have hBm := fun k ↦ (hB' k).1; have hBL := fun k ↦ (hB' k).2
  have hCm := fun k ↦ (hC' k).1; have hCL := fun k ↦ (hC' k).2
  obtain ⟨K, hK, hstab⟩ := perturbedFBSDESolution_sub_sq_le hw hcoeff hdm
  obtain ⟨CI, hCI, hincr⟩ := norm_incrMap_sub_sq_le hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL
    hCm hCL hbG hbA hbB hbC
  let δ₀ : ℝ := 1 / (2 * Real.sqrt (K * CI))
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀, fun α₀ ⟨hα₀0, hα₀1⟩ hα₀ δ ⟨hδ0, hδ_le⟩ _ p ↦ ?_⟩
  let q := incrMap hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL
  let T : CoupledPathL2 ℱ P n → CoupledPathL2 ℱ P n := fun z ↦
    Classical.choose (hα₀ (p + δ • q z)).exists
  have hT_sol : ∀ z, IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α₀
      (p + δ • q z) (T z).fst (T z).snd := fun z ↦
    Classical.choose_spec (hα₀ (p + δ • q z)).exists
  have hT_uniq : ∀ z Z, IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α₀
      (p + δ • q z) Z.fst Z.snd → Z = T z := fun z Z hZ ↦
    (hα₀ (p + δ • q z)).unique hZ (hT_sol z)
  have hT_lip : LipschitzWith (1 / 2 : ℝ≥0) T := LipschitzWith.of_dist_le_mul fun z z_bar ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hst := hstab α₀ ⟨hα₀0, hα₀1.le⟩ (p + δ • q z) (p + δ • q z_bar) (T z) (T z_bar)
      (hT_sol z) (hT_sol z_bar)
    have hpd : (p + δ • q z) - (p + δ • q z_bar) = δ • (q z - q z_bar) := by
      simp only [smul_sub]; abel
    rw [hpd, norm_smul, Real.norm_of_nonneg hδ0.le, mul_pow] at hst
    have hbd := hst.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hincr z z_bar) (sq_nonneg δ)) hK.le)
    have hδsq : K * (δ ^ 2 * CI) ≤ 1 / 4 := by
      have hsq : δ ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ hδ0.le hδ_le 2
      have hδ₀sq : δ₀ ^ 2 = 1 / (4 * (K * CI)) := by
        simp only [δ₀, div_pow, one_pow, mul_pow]
        rw [Real.sq_sqrt (by positivity)]; ring
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ K * CI)
      rw [hδ₀sq] at hmul
      calc K * (δ ^ 2 * CI) = (K * CI) * δ ^ 2 := by ring
        _ ≤ (K * CI) * (1 / (4 * (K * CI))) := hmul
        _ = 1 / 4 := by field_simp [hK.ne', hCI.ne']
    have hcomb : ‖T z - T z_bar‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖z - z_bar‖) ^ 2 :=
      hbd.trans (by
        calc K * (δ ^ 2 * (CI * ‖z - z_bar‖ ^ 2)) =
            (K * (δ ^ 2 * CI)) * ‖z - z_bar‖ ^ 2 := by ring
          _ ≤ (1 / 4) * ‖z - z_bar‖ ^ 2 := mul_le_mul_of_nonneg_right hδsq (sq_nonneg _)
          _ = ((1 / 2 : ℝ) * ‖z - z_bar‖) ^ 2 := by ring)
    exact (abs_le_of_sq_le_sq' hcomb (by positivity)).2
  have hT_con : ContractingWith (1 / 2 : ℝ≥0) T := ⟨by norm_num, hT_lip⟩
  have hfix : ∀ Z : CoupledPathL2 ℱ P n, Function.IsFixedPt T Z ↔
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C (α₀ + δ) p Z.fst Z.snd := fun Z ↦ by
    rw [isPerturbedFBSDESolution_add_iff hw hcoeff μ ν M hGm hGL hAm hAL hBm hBL hCm hCL α₀ δ p Z]
    refine ⟨fun h ↦ ?_, fun h ↦ (hT_uniq Z Z h).symm⟩
    change T Z = Z at h
    have hZ1 : Z.fst = (T Z).fst := congrArg (fun u : CoupledPathL2 ℱ P n ↦ u.fst) h.symm
    have hZ2 : Z.snd = (T Z).snd := congrArg (fun u : CoupledPathL2 ℱ P n ↦ u.snd) h.symm
    rw [hZ1, hZ2]; exact hT_sol Z
  obtain ⟨Z, hZ_fix, _⟩ := hT_con.exists_fixedPoint 0 (edist_ne_top _ _)
  exact ⟨Z, (hfix Z).mp hZ_fix, fun Z' hZ' ↦ hT_con.fixedPoint_unique' ((hfix Z').mpr hZ') hZ_fix⟩

end ContinuationStep

end Papers.arxiv_2410_01749
