module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.QuantumTrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Sequential Bipartite Composition and `n`-Fold Repetition of Quantum Trees

Bipartite sequential composition (`QuantumTree.pairTree`) and `n`-fold independent repetition
(`QuantumTree.seqTrees`) preserving query-count convolutions, expected cost additivity, variance
additivity, and coordinate/joint Born-rule error bounds (`Proof_additivity.tex:102–141`,
`Proof_algorithms.tex:95–126`).
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

namespace QuantumTree

section Seq

variable {Idx QIn QOut HOut COut : Type*}
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut]

/-- Canonical equivalence `Fin (|W| * anc) ≃ W × Fin anc`. -/
@[expose] noncomputable def leftAncEquiv (W : Type*) [Fintype W] (anc : ℕ) :
    Fin (Fintype.card W * anc) ≃ W × Fin anc :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin W).symm (Equiv.refl (Fin anc)))

private theorem leftAnc_ancProd_val {W Q : Type*} [Fintype W] [Fintype Q]
    (anc : ℕ) (w : W) (a : Fin anc) (q : Q) :
    ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) Q).symm
      ((leftAncEquiv W anc).symm (w, a), q)).val =
    ((leftAncEquiv W (anc * Fintype.card Q)).symm
      (w, (QuantumChannel.ancProdEquiv anc Q).symm (a, q))).val := by
  simp [QuantumChannel.ancProdEquiv_eq, leftAncEquiv]
  ring

private theorem amplified_leftAnc_kronecker {W : Type*} [Fintype W]
    (Φ : QuantumChannel QIn QOut) (anc : ℕ) (σ : Matrix W W ℂ)
    (ρ : Matrix (Fin (anc * Fintype.card QIn)) (Fin (anc * Fintype.card QIn)) ℂ) :
    ((Φ.amplified (Fintype.card W * anc)).apply
        (Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
          (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
          (Matrix.reindex (leftAncEquiv W (anc * Fintype.card QIn)).symm
            (leftAncEquiv W (anc * Fintype.card QIn)).symm (σ ⊗ₖ ρ)))) =
      Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
        (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
        (Matrix.reindex (leftAncEquiv W (anc * Fintype.card QOut)).symm
          (leftAncEquiv W (anc * Fintype.card QOut)).symm
          (σ ⊗ₖ (Φ.amplified anc).apply ρ)) := by
  ext i₁ i₂
  rcases hp₁ : QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut i₁ with ⟨wa₁, y₁⟩
  rcases hp₂ : QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut i₂ with ⟨wa₂, y₂⟩
  rcases hw₁ : leftAncEquiv W anc wa₁ with ⟨w₁, a₁⟩
  rcases hw₂ : leftAncEquiv W anc wa₂ with ⟨w₂, a₂⟩
  have hi₁ : (leftAncEquiv W (anc * Fintype.card QOut))
      ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm i₁) =
      (w₁, (QuantumChannel.ancProdEquiv anc QOut).symm (a₁, y₁)) := by
    apply (leftAncEquiv W (anc * Fintype.card QOut)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    have h1 : i₁ = (QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut).symm
        ((leftAncEquiv W anc).symm (w₁, a₁), y₁) := by
      rw [← hw₁, Equiv.symm_apply_apply, ← hp₁, Equiv.symm_apply_apply]
    change i₁.val = _
    simpa [h1] using leftAnc_ancProd_val anc w₁ a₁ y₁
  have hi₂ : (leftAncEquiv W (anc * Fintype.card QOut))
      ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm i₂) =
      (w₂, (QuantumChannel.ancProdEquiv anc QOut).symm (a₂, y₂)) := by
    apply (leftAncEquiv W (anc * Fintype.card QOut)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    have h2 : i₂ = (QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut).symm
        ((leftAncEquiv W anc).symm (w₂, a₂), y₂) := by
      rw [← hw₂, Equiv.symm_apply_apply, ← hp₂, Equiv.symm_apply_apply]
    change i₂.val = _
    simpa [h2] using leftAnc_ancProd_val anc w₂ a₂ y₂
  have hx₁ : ∀ x₁ : QIn, (leftAncEquiv W (anc * Fintype.card QIn))
      ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm
        ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QIn).symm (wa₁, x₁))) =
      (w₁, (QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁)) := fun x₁ ↦ by
    apply (leftAncEquiv W (anc * Fintype.card QIn)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    have : wa₁ = (leftAncEquiv W anc).symm (w₁, a₁) := by rw [← hw₁, Equiv.symm_apply_apply]
    change ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QIn).symm (wa₁, x₁)).val = _
    simpa [this] using leftAnc_ancProd_val anc w₁ a₁ x₁
  have hx₂ : ∀ x₂ : QIn, (leftAncEquiv W (anc * Fintype.card QIn))
      ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm
        ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QIn).symm (wa₂, x₂))) =
      (w₂, (QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)) := fun x₂ ↦ by
    apply (leftAncEquiv W (anc * Fintype.card QIn)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    have : wa₂ = (leftAncEquiv W anc).symm (w₂, a₂) := by rw [← hw₂, Equiv.symm_apply_apply]
    change ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QIn).symm (wa₂, x₂)).val = _
    simpa [this] using leftAnc_ancProd_val anc w₂ a₂ x₂
  have hrhs : (Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
      (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
      (Matrix.reindex (leftAncEquiv W (anc * Fintype.card QOut)).symm
        (leftAncEquiv W (anc * Fintype.card QOut)).symm
        (σ ⊗ₖ (Φ.amplified anc).apply ρ))) i₁ i₂ =
      σ w₁ w₂ * (Φ.apply (Matrix.of fun x₁ x₂ : QIn ↦
        ρ ((QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
          ((QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)))) y₁ y₂ := by
    change (σ ⊗ₖ (Φ.amplified anc).apply ρ)
      ((leftAncEquiv W (anc * Fintype.card QOut))
        ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm i₁))
      ((leftAncEquiv W (anc * Fintype.card QOut))
        ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm i₂)) = _
    rw [hi₁, hi₂, kroneckerMap_apply, QuantumChannel.apply_amplified_eq]
    simp
  have hlhs : ((Φ.amplified (Fintype.card W * anc)).apply
      (Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
        (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
        (Matrix.reindex (leftAncEquiv W (anc * Fintype.card QIn)).symm
          (leftAncEquiv W (anc * Fintype.card QIn)).symm (σ ⊗ₖ ρ)))) i₁ i₂ =
      (Φ.apply (σ w₁ w₂ • Matrix.of fun x₁ x₂ : QIn ↦
        ρ ((QuantumChannel.ancProdEquiv anc QIn).symm (a₁, x₁))
          ((QuantumChannel.ancProdEquiv anc QIn).symm (a₂, x₂)))) y₁ y₂ := by
    rw [QuantumChannel.apply_amplified_eq]
    change Φ.apply (Matrix.of fun x₁ x₂ : QIn ↦ (σ ⊗ₖ ρ)
      ((leftAncEquiv W (anc * Fintype.card QIn))
        ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm
          ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QIn).symm
            ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut i₁).1, x₁))))
      ((leftAncEquiv W (anc * Fintype.card QIn))
        ((Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv.symm
          ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QIn).symm
            ((QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut i₂).1, x₂)))))
      (QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut i₁).2
      (QuantumChannel.ancProdEquiv (Fintype.card W * anc) QOut i₂).2 = _
    rw [hp₁, hp₂]
    dsimp only
    congr 2
    ext x₁ x₂
    exact congr_arg₂ (fun p q ↦ (σ ⊗ₖ ρ) p q) (hx₁ x₁) (hx₂ x₂)
  rw [hlhs, hrhs, QuantumChannel.apply_smul]
  rfl

omit [DecidableEq QIn] in
/-- Tensor an untouched quantum register `W` on the left of every step of `t`, pairing a fixed
classical prefix `c₁ : C₁` with `t`'s classical output. -/
@[expose] noncomputable def amplifyLeftTree (W : Type*) [Fintype W] [DecidableEq W]
    {C₁ : Type*} (c₁ : C₁) :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      QuantumTree Idx QIn QOut (W × HOut) (C₁ × COut) (Fintype.card W * anc)
  | anc, .halt m op hTP cout =>
      .halt m
        (fun a ↦ ((op a).amplifyLeft W).reindex (leftAncEquiv W anc).symm (Equiv.refl _))
        ((hTP.amplifyLeft (W := W)).reindex (leftAncEquiv W anc).symm (Equiv.refl _))
        (fun a ↦ (c₁, cout a))
  | anc, .measure m anc' op hTP next =>
      .measure m (Fintype.card W * anc')
        (fun a ↦ ((op a).amplifyLeft W).reindex
          (leftAncEquiv W anc).symm (leftAncEquiv W anc').symm)
        ((hTP.amplifyLeft (W := W)).reindex
          (leftAncEquiv W anc).symm (leftAncEquiv W anc').symm)
        (fun a ↦ (next a).amplifyLeftTree W c₁)
  | _, .call anc idx next =>
      (QuantumTree.call (Fintype.card W * anc) idx
        ((next.amplifyLeftTree W c₁).castAnc (Nat.mul_assoc _ _ _).symm)).castAnc
          (Nat.mul_assoc _ _ _)

omit [DecidableEq QIn] in
@[simp] theorem queryDepth_amplifyLeftTree (W : Type*) [Fintype W] [DecidableEq W]
    {C₁ : Type*} (c₁ : C₁) {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc) :
    (t.amplifyLeftTree W c₁).queryDepth = t.queryDepth := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [amplifyLeftTree, ih]
  | call _ _ _ ih => simp [amplifyLeftTree, ih]

private theorem stepProb_castAnc (E : Idx → QuantumChannel QIn QOut)
    {a₁ a₂ : ℕ} (h : a₁ = a₂) (t : QuantumTree Idx QIn QOut HOut COut a₁)
    (ρ : Matrix (Fin a₁) (Fin a₁) ℂ) (k : ℕ) :
    (t.castAnc h).stepProb E
        (Matrix.reindex (Fin.castOrderIso h).toEquiv (Fin.castOrderIso h).toEquiv ρ) k =
      t.stepProb E ρ k := by
  subst h
  have : Matrix.reindex (Fin.castOrderIso rfl).toEquiv (Fin.castOrderIso rfl).toEquiv ρ = ρ := by
    ext; rfl
  rw [this]; rfl

private theorem errorProb_castAnc (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut))
    {a₁ a₂ : ℕ} (h : a₁ = a₂) (t : QuantumTree Idx QIn QOut HOut COut a₁)
    (ρ : Matrix (Fin a₁) (Fin a₁) ℂ) :
    (t.castAnc h).errorProb E S
        (Matrix.reindex (Fin.castOrderIso h).toEquiv (Fin.castOrderIso h).toEquiv ρ) =
      t.errorProb E S ρ := by
  subst h
  have : Matrix.reindex (Fin.castOrderIso rfl).toEquiv (Fin.castOrderIso rfl).toEquiv ρ = ρ := by
    ext; rfl
  rw [this]; rfl

theorem stepProb_amplifyLeftTree {W : Type*} [Fintype W] [DecidableEq W]
    {C₁ : Type*} (c₁ : C₁) (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {σ : Matrix W W ℂ} (hσ : σ.PosSemidef)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    (t.amplifyLeftTree W c₁).stepProb E
        (Matrix.reindex (leftAncEquiv W anc).symm (leftAncEquiv W anc).symm (σ ⊗ₖ ρ)) k =
      σ.trace.re * t.stepProb E ρ k := by
  induction t generalizing k with
  | halt =>
    cases k with
    | zero =>
      simp only [amplifyLeftTree, stepProb_halt_zero, trace_reindex_eq, trace_kronecker_eq]
      conv_lhs => rw [← posSemidef_trace_eq_ofReal_re hσ, ← posSemidef_trace_eq_ofReal_re hρ,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    | succ => simp [amplifyLeftTree]
  | @measure anc_in _ _ op _ _ ih =>
    simp only [amplifyLeftTree, stepProb_measure, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [QuantumCPMap.apply_reindex]
    have hsimp : Matrix.reindex (leftAncEquiv W anc_in).symm.symm
        (leftAncEquiv W anc_in).symm.symm
        (Matrix.reindex (leftAncEquiv W anc_in).symm (leftAncEquiv W anc_in).symm (σ ⊗ₖ ρ)) =
        σ ⊗ₖ ρ := by ext; simp
    rw [hsimp, QuantumCPMap.apply_amplifyLeft_kronecker]
    exact ih a ((op a).posSemidef_apply hρ) k
  | call anc idx _ ih =>
    have hre : Matrix.reindex (leftAncEquiv W (anc * Fintype.card QIn)).symm
        (leftAncEquiv W (anc * Fintype.card QIn)).symm (σ ⊗ₖ ρ) =
        Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _)).toEquiv
          (Fin.castOrderIso (Nat.mul_assoc _ _ _)).toEquiv
          (Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
            (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
            (Matrix.reindex (leftAncEquiv W (anc * Fintype.card QIn)).symm
              (leftAncEquiv W (anc * Fintype.card QIn)).symm (σ ⊗ₖ ρ))) := by ext; simp
    cases k with
    | zero =>
      simp only [amplifyLeftTree]
      rw [hre, stepProb_castAnc]
      simp
    | succ k =>
      simp only [amplifyLeftTree]
      rw [hre, stepProb_castAnc]
      simp only [stepProb_call_succ]
      rw [amplified_leftAnc_kronecker, stepProb_castAnc]
      exact ih (((E idx).amplified anc).posSemidef_apply hρ) k

theorem errorProb_amplifyLeftTree_pos {W : Type*} [Fintype W] [DecidableEq W]
    {C₁ : Type*} (c₁ : C₁) (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState (W × HOut) × (C₁ × COut))) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {σ : Matrix W W ℂ} (hσ : σ.PosSemidef) (hσ_pos : 0 < σ.trace.re)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    (t.amplifyLeftTree W c₁).errorProb E S
        (Matrix.reindex (leftAncEquiv W anc).symm (leftAncEquiv W anc).symm (σ ⊗ₖ ρ)) =
      σ.trace.re * t.errorProb E
        {p | ((DensityState.ofPosSemidef hσ hσ_pos).kronecker p.1, (c₁, p.2)) ∈ S} ρ := by
  induction t with
  | @halt anc_in _ op _ cout =>
    classical
    dsimp only [amplifyLeftTree]
    rw [errorProb_halt, errorProb_halt, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    let M := (((op a).amplifyLeft W).reindex (leftAncEquiv W anc_in).symm (Equiv.refl _)).apply
      (Matrix.reindex (leftAncEquiv W anc_in).symm (leftAncEquiv W anc_in).symm (σ ⊗ₖ ρ))
    have hM : M = σ ⊗ₖ (op a).apply ρ := by
      dsimp only [M]
      rw [QuantumCPMap.apply_reindex]
      have hsimp : Matrix.reindex (leftAncEquiv W anc_in).symm.symm
          (leftAncEquiv W anc_in).symm.symm
          (Matrix.reindex (leftAncEquiv W anc_in).symm (leftAncEquiv W anc_in).symm (σ ⊗ₖ ρ)) =
          σ ⊗ₖ ρ := by ext; simp
      rw [hsimp, QuantumCPMap.apply_amplifyLeft_kronecker]
      ext; rfl
    have hτ := (op a).posSemidef_apply hρ
    have htr : M.trace.re = σ.trace.re * ((op a).apply ρ).trace.re := by
      rw [hM, trace_kronecker_eq]
      conv_lhs => rw [← posSemidef_trace_eq_ofReal_re hσ, ← posSemidef_trace_eq_ofReal_re hτ,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    change (if h : M.PosSemidef ∧ 0 < M.trace.re then
        if (DensityState.ofPosSemidef h.1 h.2, (c₁, cout a)) ∈ S then 0 else M.trace.re
      else 0) = _
    by_cases hp : 0 < ((op a).apply ρ).trace.re
    · have h1 : M.PosSemidef ∧ 0 < M.trace.re :=
        ⟨hM ▸ posSemidef_kronecker hσ hτ, by rw [htr]; exact mul_pos hσ_pos hp⟩
      have h2 : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hτ, hp⟩
      have hst : DensityState.ofPosSemidef h1.1 h1.2 =
          (DensityState.ofPosSemidef hσ hσ_pos).kronecker
            (DensityState.ofPosSemidef h2.1 h2.2) := by
        ext p q
        change Cslib.Quantum.normalizeDensity M p q = _
        rw [hM, normalizeDensity_kronecker hσ hτ]
        rfl
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      simp only [hst, Set.mem_ofPred_eq, htr]
      split_ifs <;> simp
    · have h1 : ¬(M.PosSemidef ∧ 0 < M.trace.re) := by
        rintro ⟨_, hpos⟩; rw [htr] at hpos; exact hp (pos_of_mul_pos_right hpos hσ_pos.le)
      have h2 : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) := fun hc ↦ hp hc.2
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      simp
  | @measure anc_in _ _ op _ _ ih =>
    simp only [amplifyLeftTree, errorProb_measure, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [QuantumCPMap.apply_reindex]
    have hsimp : Matrix.reindex (leftAncEquiv W anc_in).symm.symm
        (leftAncEquiv W anc_in).symm.symm
        (Matrix.reindex (leftAncEquiv W anc_in).symm (leftAncEquiv W anc_in).symm (σ ⊗ₖ ρ)) =
        σ ⊗ₖ ρ := by ext; simp
    rw [hsimp, QuantumCPMap.apply_amplifyLeft_kronecker]
    exact ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    have hre : Matrix.reindex (leftAncEquiv W (anc * Fintype.card QIn)).symm
        (leftAncEquiv W (anc * Fintype.card QIn)).symm (σ ⊗ₖ ρ) =
        Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _)).toEquiv
          (Fin.castOrderIso (Nat.mul_assoc _ _ _)).toEquiv
          (Matrix.reindex (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
            (Fin.castOrderIso (Nat.mul_assoc _ _ _).symm).toEquiv
            (Matrix.reindex (leftAncEquiv W (anc * Fintype.card QIn)).symm
              (leftAncEquiv W (anc * Fintype.card QIn)).symm (σ ⊗ₖ ρ))) := by ext; simp
    simp only [amplifyLeftTree]
    rw [hre, errorProb_castAnc]
    simp only [errorProb_call]
    rw [amplified_leftAnc_kronecker, errorProb_castAnc]
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

private theorem errorProb_amplifyLeftTree_zero {W : Type*} [Fintype W] [DecidableEq W]
    {C₁ : Type*} (c₁ : C₁) (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState (W × HOut) × (C₁ × COut))) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {σ : Matrix W W ℂ} (hσ : σ.PosSemidef) (hσ0 : σ.trace.re = 0)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    (t.amplifyLeftTree W c₁).errorProb E S
        (Matrix.reindex (leftAncEquiv W anc).symm (leftAncEquiv W anc).symm (σ ⊗ₖ ρ)) = 0 := by
  have h0 : σ = 0 := (posSemidef_trace_re_eq_zero_iff hσ).mp hσ0
  have hM : Matrix.reindex (leftAncEquiv W anc).symm (leftAncEquiv W anc).symm (σ ⊗ₖ ρ) = 0 := by
    subst h0; ext; simp
  have hpsd := posSemidef_reindex (leftAncEquiv W anc).symm (posSemidef_kronecker hσ hρ)
  exact le_antisymm ((errorProb_le_trace_re E S _ hpsd).trans (by simp [hM]))
    (errorProb_nonneg E S _ hpsd)

/-- Canonical equivalence `H₁ ≃ Fin (|H₁| * 1)`. -/
@[expose] noncomputable def unitRightEquiv (H₁ : Type*) [Fintype H₁] :
    H₁ ≃ Fin (Fintype.card H₁ * 1) :=
  (Equiv.prodPUnit H₁).symm.trans
    ((Equiv.prodCongr (Equiv.refl H₁)
      { toFun := fun _ : Unit ↦ (0 : Fin 1)
        invFun := fun _ : Fin 1 ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Subsingleton.elim 0 x }).trans
      (leftAncEquiv H₁ 1).symm)

theorem apply_reindex_unitRight {H₁ : Type*} [Fintype H₁] {anc : ℕ}
    (Φ : QuantumCPMap (Fin anc) H₁) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (Φ.reindex (Equiv.refl (Fin anc)) (unitRightEquiv H₁)).apply ρ =
      Matrix.reindex (leftAncEquiv H₁ 1).symm (leftAncEquiv H₁ 1).symm
        (Φ.apply ρ ⊗ₖ initAncilla) := by
  rw [QuantumCPMap.apply_reindex]
  ext i j
  simp [unitRightEquiv, initAncilla_eq_one, kroneckerMap_apply, Matrix.one_apply,
    Subsingleton.elim (leftAncEquiv H₁ 1 i).2 0,
    Subsingleton.elim (leftAncEquiv H₁ 1 j).2 0]

omit [DecidableEq QIn] in
/-- Sequential bipartite composition: executes `t₁` on `Sum.inl` oracles, preserves its quantum
output register `H₁`, and runs `t₂` from `initAncilla` on `Sum.inr` oracles. -/
@[expose] noncomputable def pairTree {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂] {anc₁ : ℕ}
    (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1) :
    QuantumTree (Idx₁ ⊕ Idx₂) QIn QOut (H₁ × H₂) (C₁ × C₂) anc₁ :=
  match t₁ with
  | .halt m op hTP cout =>
      .measure m (Fintype.card H₁ * 1)
        (fun a ↦ (op a).reindex (Equiv.refl (Fin anc₁)) (unitRightEquiv H₁))
        (hTP.reindex (Equiv.refl (Fin anc₁)) (unitRightEquiv H₁))
        (fun a ↦ (t₂.mapIdx Sum.inr).amplifyLeftTree H₁ (cout a))
  | .measure m anc' op hTP next =>
      .measure m anc' op hTP fun a ↦ pairTree (next a) t₂
  | .call anc idx next =>
      .call anc (Sum.inl idx) (pairTree next t₂)

omit [DecidableEq QIn] in
theorem queryDepth_pairTree_le {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂] {anc₁ : ℕ}
    (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1) :
    (pairTree t₁ t₂).queryDepth ≤ t₁.queryDepth + t₂.queryDepth := by
  induction t₁ with
  | halt =>
    simp only [pairTree, queryDepth_measure, queryDepth_halt, zero_add]
    exact Finset.sup_le fun _ _ ↦ by simp
  | measure _ _ _ _ next ih =>
    simp only [pairTree, queryDepth_measure]
    exact Finset.sup_le fun a _ ↦ (ih a).trans
      (Nat.add_le_add_right (le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)) _)
  | call _ _ _ ih =>
    simp only [pairTree, queryDepth_call]; omega

/-- Convolution formula for `stepProb` of `pairTree`. -/
theorem stepProb_pairTree {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    (E₁ : Idx₁ → QuantumChannel QIn QOut) (E₂ : Idx₂ → QuantumChannel QIn QOut) {anc₁ : ℕ}
    (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1)
    {ρ : Matrix (Fin anc₁) (Fin anc₁) ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    (pairTree t₁ t₂).stepProb (Sum.elim E₁ E₂) ρ k =
      ∑ p ∈ Finset.antidiagonal k,
        t₁.stepProb E₁ ρ p.1 * t₂.stepProb E₂ initAncilla p.2 := by
  induction t₁ generalizing k with
  | halt m op hTP cout =>
    simp only [pairTree, stepProb_measure]
    have hterm : ∀ a : Fin m,
        ((t₂.mapIdx Sum.inr).amplifyLeftTree H₁ (cout a)).stepProb (Sum.elim E₁ E₂)
          (((op a).reindex (Equiv.refl _) (unitRightEquiv H₁)).apply ρ) k =
        ((op a).apply ρ).trace.re * t₂.stepProb E₂ initAncilla k := fun a ↦ by
      rw [apply_reindex_unitRight,
        stepProb_amplifyLeftTree _ _ _ ((op a).posSemidef_apply hρ) posSemidef_initAncilla,
        stepProb_mapIdx]
      rfl
    simp_rw [hterm, ← sum_mul, sum_trace_re_of_isTracePreservingFamily hTP ρ]
    rw [sum_eq_single ((0, k) : ℕ × ℕ)]
    · rfl
    · rintro ⟨j₁, j₂⟩ hj hne
      cases j₁ with
      | zero =>
        have : j₂ = k := by simpa [mem_antidiagonal] using hj
        exact (hne (by subst this; rfl)).elim
      | succ => simp
    · simp [mem_antidiagonal]
  | measure _ _ op _ _ ih =>
    simp only [pairTree, stepProb_measure, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ) k
  | call anc idx _ ih =>
    cases k with
    | zero => simp [pairTree]
    | succ k =>
      simp only [pairTree, stepProb_call_succ, Sum.elim_inl]
      rw [ih (((E₁ idx).amplified anc).posSemidef_apply hρ) k,
        Nat.antidiagonal_succ, sum_cons]
      simp

/-- Expected cost additivity for `pairTree`. -/
theorem expectedCost_pairTree {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    (E₁ : Idx₁ → QuantumChannel QIn QOut) (E₂ : Idx₂ → QuantumChannel QIn QOut) {anc₁ : ℕ}
    (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1)
    {ρ : Matrix (Fin anc₁) (Fin anc₁) ℂ} (hρ : ρ.PosSemidef) :
    (pairTree t₁ t₂).expectedCost (Sum.elim E₁ E₂) ρ =
      t₁.expectedCost E₁ ρ + ρ.trace.re * t₂.expectedCost E₂ initAncilla := by
  rw [(pairTree t₁ t₂).expectedCost_eq_sum_stepProb _ ρ (queryDepth_pairTree_le t₁ t₂)]
  simp_rw [stepProb_pairTree E₁ E₂ t₁ t₂ hρ, mul_sum]
  rw [sum_sigma']
  have hprod : ∑ j₁ ∈ range (t₁.queryDepth + 1), ∑ j₂ ∈ range (t₂.queryDepth + 1),
      ((j₁ + j₂ : ℕ) : ℝ) * (t₁.stepProb E₁ ρ j₁ * t₂.stepProb E₂ initAncilla j₂) =
      t₁.expectedCost E₁ ρ + ρ.trace.re * t₂.expectedCost E₂ initAncilla := by
    simp only [Nat.cast_add, add_mul, sum_add_distrib]
    have h1 : ∑ x ∈ range (t₁.queryDepth + 1), ∑ y ∈ range (t₂.queryDepth + 1),
        (x : ℝ) * (t₁.stepProb E₁ ρ x * t₂.stepProb E₂ initAncilla y) =
        t₁.expectedCost E₁ ρ := by
      simp_rw [← mul_assoc, ← mul_sum, t₂.sum_stepProb E₂ initAncilla le_rfl,
        trace_re_initAncilla, mul_one]
      exact (t₁.expectedCost_eq_sum_stepProb E₁ ρ le_rfl).symm
    have h2 : ∑ x ∈ range (t₁.queryDepth + 1), ∑ y ∈ range (t₂.queryDepth + 1),
        (y : ℝ) * (t₁.stepProb E₁ ρ x * t₂.stepProb E₂ initAncilla y) =
        ρ.trace.re * t₂.expectedCost E₂ initAncilla := by
      have hcomm : ∀ x y : ℕ,
          (y : ℝ) * (t₁.stepProb E₁ ρ x * t₂.stepProb E₂ initAncilla y) =
          t₁.stepProb E₁ ρ x * ((y : ℝ) * t₂.stepProb E₂ initAncilla y) := fun _ _ ↦ by ring
      simp_rw [hcomm, ← mul_sum, ← t₂.expectedCost_eq_sum_stepProb E₂ initAncilla le_rfl,
        ← sum_mul, t₁.sum_stepProb E₁ ρ le_rfl]
    rw [h1, h2]
  rw [← hprod, ← sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨k, j₁, j₂⟩ _ hne
    dsimp only at hne ⊢
    simp only [mem_product, mem_range]
    refine ⟨?_, ?_⟩
    · by_contra h1
      exact hne (by rw [t₁.stepProb_eq_zero_of_lt E₁ ρ (by omega), zero_mul, mul_zero])
    · by_contra h2
      exact hne (by rw [t₂.stepProb_eq_zero_of_lt E₂ initAncilla (by omega), mul_zero, mul_zero])
  · rintro ⟨k₁, p₁⟩ hx₁ _ ⟨k₂, p₂⟩ hx₂ _ hp
    dsimp only at hp
    subst hp
    exact Sigma.ext ((mem_antidiagonal.mp (mem_sigma.mp hx₁).2).symm.trans
      (mem_antidiagonal.mp (mem_sigma.mp hx₂).2)) HEq.rfl
  · rintro ⟨j₁, j₂⟩ hp hne
    rw [mem_product, mem_range, mem_range] at hp
    exact ⟨⟨j₁ + j₂, (j₁, j₂)⟩,
      mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_antidiagonal.mpr rfl⟩, hne, rfl⟩
  · rintro ⟨k, j₁, j₂⟩ hx _
    rw [mem_antidiagonal.mp (mem_sigma.mp hx).2]

/-- Second moment formula for `pairTree`. -/
theorem expectedSqCost_pairTree {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    (E₁ : Idx₁ → QuantumChannel QIn QOut) (E₂ : Idx₂ → QuantumChannel QIn QOut) {anc₁ : ℕ}
    (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1)
    {ρ : Matrix (Fin anc₁) (Fin anc₁) ℂ} (hρ : ρ.PosSemidef) :
    (pairTree t₁ t₂).expectedSqCost (Sum.elim E₁ E₂) ρ =
      t₁.expectedSqCost E₁ ρ +
        2 * t₁.expectedCost E₁ ρ * t₂.expectedCost E₂ initAncilla +
        ρ.trace.re * t₂.expectedSqCost E₂ initAncilla := by
  rw [(pairTree t₁ t₂).expectedSqCost_eq_sum_stepProb _ ρ (queryDepth_pairTree_le t₁ t₂)]
  simp_rw [stepProb_pairTree E₁ E₂ t₁ t₂ hρ, mul_sum]
  rw [sum_sigma']
  have hprod : ∑ j₁ ∈ range (t₁.queryDepth + 1), ∑ j₂ ∈ range (t₂.queryDepth + 1),
      (((j₁ + j₂ : ℕ) : ℝ) ^ 2) * (t₁.stepProb E₁ ρ j₁ * t₂.stepProb E₂ initAncilla j₂) =
      t₁.expectedSqCost E₁ ρ +
        2 * t₁.expectedCost E₁ ρ * t₂.expectedCost E₂ initAncilla +
        ρ.trace.re * t₂.expectedSqCost E₂ initAncilla := by
    have hexp : ∀ x y : ℕ,
        (((x + y : ℕ) : ℝ) ^ 2) * (t₁.stepProb E₁ ρ x * t₂.stepProb E₂ initAncilla y) =
        (((x : ℝ) ^ 2) * t₁.stepProb E₁ ρ x) * t₂.stepProb E₂ initAncilla y +
          2 * ((x : ℝ) * t₁.stepProb E₁ ρ x) * ((y : ℝ) * t₂.stepProb E₂ initAncilla y) +
          t₁.stepProb E₁ ρ x * (((y : ℝ) ^ 2) * t₂.stepProb E₂ initAncilla y) :=
      fun _ _ ↦ by push_cast; ring
    simp_rw [hexp, sum_add_distrib]
    congr 1
    · congr 1
      · simp_rw [← mul_sum, t₂.sum_stepProb E₂ initAncilla le_rfl, trace_re_initAncilla, mul_one]
        rfl
      · simp_rw [← mul_sum, ← t₂.expectedCost_eq_sum_stepProb E₂ initAncilla le_rfl,
          ← sum_mul, mul_assoc, ← mul_sum, ← t₁.expectedCost_eq_sum_stepProb E₁ ρ le_rfl]
        ring
    · simp_rw [← mul_sum]
      rw [← sum_mul, t₁.sum_stepProb E₁ ρ le_rfl]
      rfl
  rw [← hprod, ← sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨k, j₁, j₂⟩ _ hne
    dsimp only at hne ⊢
    simp only [mem_product, mem_range]
    refine ⟨?_, ?_⟩
    · by_contra h1
      exact hne (by rw [t₁.stepProb_eq_zero_of_lt E₁ ρ (by omega), zero_mul, mul_zero])
    · by_contra h2
      exact hne (by rw [t₂.stepProb_eq_zero_of_lt E₂ initAncilla (by omega), mul_zero, mul_zero])
  · rintro ⟨k₁, p₁⟩ hx₁ _ ⟨k₂, p₂⟩ hx₂ _ hp
    dsimp only at hp
    subst hp
    exact Sigma.ext ((mem_antidiagonal.mp (mem_sigma.mp hx₁).2).symm.trans
      (mem_antidiagonal.mp (mem_sigma.mp hx₂).2)) HEq.rfl
  · rintro ⟨j₁, j₂⟩ hp hne
    rw [mem_product, mem_range, mem_range] at hp
    exact ⟨⟨j₁ + j₂, (j₁, j₂)⟩,
      mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_antidiagonal.mpr rfl⟩, hne, rfl⟩
  · rintro ⟨k, j₁, j₂⟩ hx _
    rw [mem_antidiagonal.mp (mem_sigma.mp hx).2]

private theorem errorProb_pairTree_fst {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    (E₁ : Idx₁ → QuantumChannel QIn QOut) (E₂ : Idx₂ → QuantumChannel QIn QOut)
    (S₁ : Set (DensityState H₁ × C₁))
    {A : Set (DensityState (H₁ × H₂) × (C₁ × C₂))}
    (hA : ∀ (q₁ : DensityState H₁) (q₂ : DensityState H₂) c₁ c₂,
      (q₁.kronecker q₂, (c₁, c₂)) ∈ A ↔ (q₁, c₁) ∈ S₁)
    {anc₁ : ℕ} (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1)
    {ρ : Matrix (Fin anc₁) (Fin anc₁) ℂ} (hρ : ρ.PosSemidef) :
    (pairTree t₁ t₂).errorProb (Sum.elim E₁ E₂) A ρ = t₁.errorProb E₁ S₁ ρ := by
  have huniv : ∀ S' : Set (DensityState H₂ × C₂), (∀ x, x ∈ S') →
      ∀ {anc} (u : QuantumTree Idx₂ QIn QOut H₂ C₂ anc) M, u.errorProb E₂ S' M = 0 := by
    intro S' hS' anc u
    induction u with
    | halt => intro M; classical simp [errorProb_halt, hS']
    | measure _ _ _ _ _ ih => intro M; simp [ih]
    | call _ _ _ ih => intro M; simp [ih]
  have hempty : ∀ S' : Set (DensityState H₂ × C₂), (∀ x, x ∉ S') →
      ∀ {anc} (u : QuantumTree Idx₂ QIn QOut H₂ C₂ anc) {M : Matrix (Fin anc) (Fin anc) ℂ},
        M.PosSemidef → u.errorProb E₂ S' M = M.trace.re := by
    intro S' hS' anc u
    induction u with
    | halt _ op hTP _ =>
      intro M hM; classical
      rw [errorProb_halt, ← sum_trace_re_of_isTracePreservingFamily hTP M]
      refine sum_congr rfl fun a _ ↦ ?_
      have hσ := (op a).posSemidef_apply hM
      by_cases hp : 0 < ((op a).apply M).trace.re
      · have h : ((op a).apply M).PosSemidef ∧ 0 < ((op a).apply M).trace.re := ⟨hσ, hp⟩
        rw [dite_eq_left_of_eq_true (eq_true h)]
        simp [hS']
      · have h0 := le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg hσ)
        have h : ¬(((op a).apply M).PosSemidef ∧ 0 < ((op a).apply M).trace.re) :=
          fun hc ↦ hp hc.2
        rw [dite_eq_right_of_eq_false (eq_false h), h0]
    | measure _ _ op hTP _ ih =>
      intro M hM
      rw [← sum_trace_re_of_isTracePreservingFamily hTP M]
      exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hM)
    | call anc idx _ ih =>
      intro M hM
      rw [errorProb_call, ih (((E₂ idx).amplified anc).posSemidef_apply hM),
        QuantumChannel.trace_apply]
  induction t₁ with
  | halt _ op _ cout =>
    classical
    dsimp only [pairTree]
    rw [errorProb_measure, errorProb_halt]
    refine sum_congr rfl fun a _ ↦ ?_
    have hσ := (op a).posSemidef_apply hρ
    rw [apply_reindex_unitRight]
    by_cases hp : 0 < ((op a).apply ρ).trace.re
    · have h : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hσ, hp⟩
      rw [errorProb_amplifyLeftTree_pos _ _ _ _ hσ hp posSemidef_initAncilla, errorProb_mapIdx]
      change _ * t₂.errorProb E₂ _ initAncilla = _
      by_cases hmem : (DensityState.ofPosSemidef hσ hp, cout a) ∈ S₁
      · rw [huniv _ (fun ⟨q₂, c₂⟩ ↦ (hA _ q₂ _ c₂).mpr hmem), mul_zero]
        rw [dite_eq_left_of_eq_true (eq_true h)]
        simp [hmem]
      · rw [hempty _ (fun ⟨q₂, c₂⟩ hc ↦ hmem ((hA _ q₂ _ c₂).mp hc)) t₂ posSemidef_initAncilla,
          trace_re_initAncilla, mul_one]
        rw [dite_eq_left_of_eq_true (eq_true h)]
        simp [hmem]
    · have h0 := le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg hσ)
      have h : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) := fun hc ↦ hp hc.2
      rw [errorProb_amplifyLeftTree_zero _ _ _ _ hσ h0 posSemidef_initAncilla]
      rw [dite_eq_right_of_eq_false (eq_false h)]
  | measure _ _ op _ _ ih =>
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact ih (((E₁ idx).amplified anc).posSemidef_apply hρ)

private theorem errorProb_pairTree_snd {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    (E₁ : Idx₁ → QuantumChannel QIn QOut) (E₂ : Idx₂ → QuantumChannel QIn QOut)
    (S₂ : Set (DensityState H₂ × C₂))
    {A : Set (DensityState (H₁ × H₂) × (C₁ × C₂))}
    (hA : ∀ (q₁ : DensityState H₁) (q₂ : DensityState H₂) c₁ c₂,
      (q₁.kronecker q₂, (c₁, c₂)) ∈ A ↔ (q₂, c₂) ∈ S₂)
    {anc₁ : ℕ} (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1)
    {ρ : Matrix (Fin anc₁) (Fin anc₁) ℂ} (hρ : ρ.PosSemidef) :
    (pairTree t₁ t₂).errorProb (Sum.elim E₁ E₂) A ρ =
      ρ.trace.re * t₂.errorProb E₂ S₂ initAncilla := by
  induction t₁ with
  | halt _ op hTP _ =>
    dsimp only [pairTree]
    rw [errorProb_measure, ← sum_trace_re_of_isTracePreservingFamily hTP ρ, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    have hσ := (op a).posSemidef_apply hρ
    rw [apply_reindex_unitRight]
    by_cases hp : 0 < ((op a).apply ρ).trace.re
    · rw [errorProb_amplifyLeftTree_pos _ _ _ _ hσ hp posSemidef_initAncilla, errorProb_mapIdx]
      congr 2; ext ⟨q₂, c₂⟩; exact hA _ q₂ _ c₂
    · have h0 := le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg hσ)
      rw [errorProb_amplifyLeftTree_zero _ _ _ _ hσ h0 posSemidef_initAncilla, h0, zero_mul]
  | measure _ _ op hTP _ ih =>
    rw [← sum_trace_re_of_isTracePreservingFamily hTP ρ, sum_mul]
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    simp only [pairTree, errorProb_call, Sum.elim_inl]
    rw [ih (((E₁ idx).amplified anc).posSemidef_apply hρ), QuantumChannel.trace_apply]

private theorem errorProb_pairTree_and_le {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    (E₁ : Idx₁ → QuantumChannel QIn QOut) (E₂ : Idx₂ → QuantumChannel QIn QOut)
    (S₁ : Set (DensityState H₁ × C₁)) (S₂ : Set (DensityState H₂ × C₂))
    {A : Set (DensityState (H₁ × H₂) × (C₁ × C₂))}
    (hA : ∀ (q₁ : DensityState H₁) (q₂ : DensityState H₂) c₁ c₂,
      (q₁, c₁) ∈ S₁ → (q₂, c₂) ∈ S₂ → (q₁.kronecker q₂, (c₁, c₂)) ∈ A)
    {anc₁ : ℕ} (t₁ : QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁)
    (t₂ : QuantumTree Idx₂ QIn QOut H₂ C₂ 1)
    {ρ : Matrix (Fin anc₁) (Fin anc₁) ℂ} (hρ : ρ.PosSemidef) :
    (pairTree t₁ t₂).errorProb (Sum.elim E₁ E₂) A ρ ≤
      t₁.errorProb E₁ S₁ ρ + ρ.trace.re * t₂.errorProb E₂ S₂ initAncilla := by
  induction t₁ with
  | halt _ op hTP cout =>
    classical
    dsimp only [pairTree]
    rw [errorProb_measure, errorProb_halt, ← sum_trace_re_of_isTracePreservingFamily hTP ρ, sum_mul,
      ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    have hσ := (op a).posSemidef_apply hρ
    rw [apply_reindex_unitRight]
    by_cases hp : 0 < ((op a).apply ρ).trace.re
    · have h : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hσ, hp⟩
      rw [errorProb_amplifyLeftTree_pos _ _ _ _ hσ hp posSemidef_initAncilla, errorProb_mapIdx]
      let S' : Set (DensityState H₂ × C₂) :=
        {p | ((DensityState.ofPosSemidef hσ hp).kronecker p.1, (cout a, p.2)) ∈ A}
      change _ * t₂.errorProb E₂ S' initAncilla ≤ _
      by_cases hmem : (DensityState.ofPosSemidef hσ hp, cout a) ∈ S₁
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        simp only [hmem, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_left
          (t₂.errorProb_mono E₂ (fun ⟨q₂, c₂⟩ h2 ↦ hA _ q₂ _ c₂ hmem h2) posSemidef_initAncilla)
          hp.le
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        simp only [hmem, ↓reduceIte]
        have hle := mul_le_mul_of_nonneg_left
          (t₂.errorProb_le_trace_re E₂ S' posSemidef_initAncilla) hp.le
        rw [trace_re_initAncilla, mul_one] at hle
        exact hle.trans (le_add_of_nonneg_right
          (mul_nonneg hp.le (t₂.errorProb_nonneg E₂ S₂ posSemidef_initAncilla)))
    · have h0 := le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg hσ)
      have h : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) := fun hc ↦ hp hc.2
      rw [dite_eq_right_of_eq_false (eq_false h),
        errorProb_amplifyLeftTree_zero _ _ _ _ hσ h0 posSemidef_initAncilla, h0, zero_mul, add_zero]
  | measure _ _ op hTP _ ih =>
    dsimp only [pairTree]
    rw [errorProb_measure, errorProb_measure, ← sum_trace_re_of_isTracePreservingFamily hTP ρ,
      sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    dsimp only [pairTree]
    rw [errorProb_call, errorProb_call]
    exact (ih (((E₁ idx).amplified anc).posSemidef_apply hρ)).trans_eq
      (by rw [QuantumChannel.trace_apply])

/-- Reindex a bipartite density state on `H × (Fin n → H)` to `Fin (n + 1) → H`. -/
@[expose] noncomputable def consDensityState {n : ℕ} {H : Type*} [Fintype H]
    (p : DensityState (H × (Fin n → H))) : DensityState (Fin (n + 1) → H) :=
  let e : H × (Fin n → H) ≃ (Fin (n + 1) → H) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ H)
  ⟨Matrix.reindex e e p.mat,
    ⟨posSemidef_reindex e p.isDensity.posSemidef,
      by rw [trace_reindex_eq, p.isDensity.trace_eq_one]⟩⟩

/-- Unitary reindexing channel from `H × (Fin n → H)` to `Fin (n + 1) → H`. -/
@[expose] noncomputable def consReindexChannel (n : ℕ) (H : Type*) [Fintype H] [DecidableEq H] :
    QuantumChannel (H × (Fin n → H)) (Fin (n + 1) → H) :=
  let e : H × (Fin n → H) ≃ (Fin (n + 1) → H) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ H)
  ⟨(QuantumCPMap.id (H × (Fin n → H))).reindex (Equiv.refl _) e, by
    simp [QuantumCPMap.dualOne_reindex]⟩

private theorem errorProb_mapHOut_consReindex [DecidableEq HOut] (n : ℕ)
    (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState (Fin (n + 1) → HOut) × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut (HOut × (Fin n → HOut)) COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    (t.mapHOut (consReindexChannel n HOut)).errorProb E S ρ =
      t.errorProb E {p | (consDensityState p.1, p.2) ∈ S} ρ := by
  let e : HOut × (Fin n → HOut) ≃ (Fin (n + 1) → HOut) :=
    Fin.consEquiv (fun _ : Fin (n + 1) ↦ HOut)
  induction t with
  | halt _ op _ cout =>
    classical
    rw [mapHOut_halt, errorProb_halt, errorProb_halt]
    refine sum_congr rfl fun a _ ↦ ?_
    let M := ((consReindexChannel n HOut).toQuantumCPMap.comp (op a)).apply ρ
    have hσ := (op a).posSemidef_apply hρ
    have heq : M = Matrix.reindex e e ((op a).apply ρ) := by
      dsimp only [M]
      simp only [consReindexChannel, QuantumCPMap.apply_comp, QuantumCPMap.apply_reindex]
      have hrefl : Matrix.reindex (Equiv.refl _).symm (Equiv.refl _).symm ((op a).apply ρ) =
          (op a).apply ρ := by ext; rfl
      rw [hrefl, QuantumCPMap.apply_id]
    have htr : M.trace.re = ((op a).apply ρ).trace.re := by rw [heq, trace_reindex_eq]
    change (if h : M.PosSemidef ∧ 0 < M.trace.re then
        if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ S then 0 else M.trace.re
      else 0) = _
    by_cases hp : 0 < ((op a).apply ρ).trace.re
    · have h1 : M.PosSemidef ∧ 0 < M.trace.re :=
        ⟨heq ▸ posSemidef_reindex e hσ, by rw [htr]; exact hp⟩
      have h2 : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hσ, hp⟩
      have hst : DensityState.ofPosSemidef h1.1 h1.2 =
          consDensityState (DensityState.ofPosSemidef h2.1 h2.2) := by
        ext f g
        change Cslib.Quantum.normalizeDensity M f g =
          (Cslib.Quantum.normalizeDensity ((op a).apply ρ)) (e.symm f) (e.symm g)
        rw [heq, Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.normalizeDensity_apply,
          trace_reindex_eq]
        simp
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      simp only [hst, Set.mem_ofPred_eq, htr]
    · have h1 : ¬(M.PosSemidef ∧ 0 < M.trace.re) := by rw [htr]; exact fun hc ↦ hp hc.2
      have h2 : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) := fun hc ↦ hp hc.2
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  | measure _ _ op _ _ ih =>
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

private theorem marginal_consDensityState_zero (n : ℕ) (q₁ : DensityState HOut)
    (q₂ : DensityState (Fin n → HOut)) :
    (consDensityState (q₁.kronecker q₂)).marginal 0 = q₁ := by
  ext a b
  simp only [consDensityState, DensityState.marginal_mat, marginalMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, DensityState.kronecker_mat, kroneckerMap_apply]
  have hcons : ∀ g : {j : Fin (n + 1) // j ≠ 0} → HOut,
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ HOut)).symm (extendCoord 0 a g) =
        (a, fun j : Fin n ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩) ∧
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ HOut)).symm (extendCoord 0 b g) =
        (b, fun j : Fin n ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩) := fun g ↦ by
    constructor <;> apply (Fin.consEquiv (fun _ : Fin (n + 1) ↦ HOut)).injective <;>
      rw [Equiv.apply_symm_apply] <;> ext j <;>
      exact Fin.cases (by simp) (fun k ↦ by simp [Fin.succ_ne_zero]) j
  have hrw : ∀ g : {j : Fin (n + 1) // j ≠ 0} → HOut,
      q₁.mat ((Fin.consEquiv _).symm (extendCoord 0 a g)).1
          ((Fin.consEquiv _).symm (extendCoord 0 b g)).1 *
        q₂.mat ((Fin.consEquiv _).symm (extendCoord 0 a g)).2
          ((Fin.consEquiv _).symm (extendCoord 0 b g)).2 =
      q₁.mat a b *
        q₂.mat (fun j : Fin n ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩)
          (fun j : Fin n ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩) := fun g ↦ by
    rw [(hcons g).1, (hcons g).2]
  simp_rw [hrw, ← mul_sum]
  let eg : ({j : Fin (n + 1) // j ≠ 0} → HOut) ≃ (Fin n → HOut) :=
    Equiv.arrowCongr
      { toFun := fun j ↦ j.1.pred j.2
        invFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
        left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.succ_pred j hj)
        right_inv := fun k ↦ Fin.pred_succ k } (Equiv.refl HOut)
  have hsum : (∑ g : {j : Fin (n + 1) // j ≠ 0} → HOut,
      q₂.mat (fun j ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩)
        (fun j ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩)) = q₂.mat.trace := by
    rw [← Equiv.sum_comp eg.symm]
    exact sum_congr rfl fun f _ ↦ by
      have : (fun j : Fin n ↦ eg.symm f ⟨j.succ, Fin.succ_ne_zero j⟩) = f := by ext j; simp [eg]
      simp [this]
  rw [hsum, q₂.isDensity.trace_eq_one, mul_one]

private theorem marginal_consDensityState_succ [Nonempty HOut] (n : ℕ) (q₁ : DensityState HOut)
    (q₂ : DensityState (Fin n → HOut)) (i : Fin n) :
    (consDensityState (q₁.kronecker q₂)).marginal i.succ = q₂.marginal i := by
  let h₀ : HOut := Classical.arbitrary HOut
  ext a b
  simp only [consDensityState, DensityState.marginal_mat, marginalMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, DensityState.kronecker_mat, kroneckerMap_apply]
  let splitG : ({j : Fin (n + 1) // j ≠ i.succ} → HOut) ≃
      HOut × ({k : Fin n // k ≠ i} → HOut) :=
    { toFun := fun g ↦
        (g ⟨0, (Fin.succ_ne_zero i).symm⟩,
          fun ⟨k, hk⟩ ↦ g ⟨k.succ, fun h ↦ hk (Fin.succ_inj.mp h)⟩)
      invFun := fun p ⟨j, _⟩ ↦
        Fin.cases p.1 (fun k ↦ if hki : k = i then h₀ else p.2 ⟨k, hki⟩) j
      left_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by
        cases j using Fin.cases with
        | zero => rfl
        | succ k =>
          have hki : k ≠ i := fun h ↦ hj (congrArg Fin.succ h)
          simp [hki]
      right_inv := fun ⟨x, h⟩ ↦
        Prod.ext rfl (funext fun ⟨k, hk⟩ ↦ by simp [hk]) }
  rw [← Equiv.sum_comp splitG.symm, Fintype.sum_prod_type]
  have hcons : ∀ (c : HOut) (x : HOut) (h : {k : Fin n // k ≠ i} → HOut),
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ HOut)).symm
        (extendCoord i.succ c (splitG.symm (x, h))) = (x, extendCoord i c h) := fun c x h ↦ by
    apply (Fin.consEquiv (fun _ : Fin (n + 1) ↦ HOut)).injective
    rw [Equiv.apply_symm_apply]
    ext j
    refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm, splitG]) (fun k ↦ ?_) j
    by_cases hki : k = i
    · subst hki; simp
    · have hne : k.succ ≠ i.succ := fun hc ↦ hki (Fin.succ_inj.mp hc)
      simp [hki, hne, splitG]
  have hrw : ∀ (x : HOut) (h : {k : Fin n // k ≠ i} → HOut),
      q₁.mat ((Fin.consEquiv _).symm (extendCoord i.succ a (splitG.symm (x, h)))).1
          ((Fin.consEquiv _).symm (extendCoord i.succ b (splitG.symm (x, h)))).1 *
        q₂.mat ((Fin.consEquiv _).symm (extendCoord i.succ a (splitG.symm (x, h)))).2
          ((Fin.consEquiv _).symm (extendCoord i.succ b (splitG.symm (x, h)))).2 =
      q₁.mat x x * q₂.mat (extendCoord i a h) (extendCoord i b h) := fun x h ↦ by
    rw [hcons a x h, hcons b x h]
  simp_rw [hrw, ← mul_sum, ← sum_mul]
  change q₁.mat.trace * _ = _
  rw [q₁.isDensity.trace_eq_one, one_mul]

omit [DecidableEq QIn] in
/-- Sequentially execute `n` independent trees `ts : Fin n → QuantumTree Unit QIn QOut HOut COut 1`
on the `n` oracles `Fin n`, producing the `n`-fold tensor-product state on `Fin n → HOut` and
classical output tuple `Fin n → COut`. -/
@[expose] noncomputable def seqTrees [DecidableEq HOut] :
    ∀ (n : ℕ), (Fin n → QuantumTree Unit QIn QOut HOut COut 1) →
      QuantumTree (Fin n) QIn QOut (Fin n → HOut) (Fin n → COut) 1
  | 0, _ =>
      haltConst 1 ⟨1, ⟨Matrix.PosSemidef.one, by simp⟩⟩ Fin.elim0
  | n + 1, ts =>
      (((pairTree (ts 0) (seqTrees n fun i ↦ ts i.succ)).mapIdx
        (Sum.elim (fun _ ↦ 0) Fin.succ)).mapCOut
        (fun p ↦ Fin.cons p.1 p.2)).mapHOut (consReindexChannel n HOut)

omit [DecidableEq QIn] in
theorem queryDepth_seqTrees_le [DecidableEq HOut] :
    ∀ (n : ℕ) (ts : Fin n → QuantumTree Unit QIn QOut HOut COut 1),
      (seqTrees n ts).queryDepth ≤ ∑ i : Fin n, (ts i).queryDepth
  | 0, _ => by simp [seqTrees]
  | n + 1, ts => by
      simp only [seqTrees, queryDepth_mapHOut, queryDepth_mapCOut, queryDepth_mapIdx,
        Fin.sum_univ_succ]
      exact (queryDepth_pairTree_le _ _).trans
        (Nat.add_le_add_left (queryDepth_seqTrees_le n _) _)

/-- Exact expected-cost additivity of `seqTrees n ts`. -/
theorem expectedCost_seqTrees [DecidableEq HOut] :
    ∀ (n : ℕ) (E : Fin n → QuantumChannel QIn QOut)
      (ts : Fin n → QuantumTree Unit QIn QOut HOut COut 1),
      (seqTrees n ts).expectedCost E initAncilla =
        ∑ i : Fin n, (ts i).expectedCost (fun _ ↦ E i) initAncilla
  | 0, _, _ => by simp [seqTrees, haltConst]
  | n + 1, E, ts => by
      simp only [seqTrees, expectedCost_mapHOut, expectedCost_mapCOut, expectedCost_mapIdx,
        Fin.sum_univ_succ]
      have hcomp : E ∘ Sum.elim (fun _ : Unit ↦ (0 : Fin (n + 1))) Fin.succ =
          Sum.elim (fun _ : Unit ↦ E 0) (fun i : Fin n ↦ E i.succ) := by
        ext (u | i) <;> rfl
      rw [hcomp, expectedCost_pairTree _ _ _ _ posSemidef_initAncilla, trace_re_initAncilla,
        one_mul, expectedCost_seqTrees n]

/-- Exact variance additivity of `seqTrees n ts`. -/
theorem variance_seqTrees [DecidableEq HOut] :
    ∀ (n : ℕ) (E : Fin n → QuantumChannel QIn QOut)
      (ts : Fin n → QuantumTree Unit QIn QOut HOut COut 1),
      (seqTrees n ts).expectedSqCost E initAncilla -
          ((seqTrees n ts).expectedCost E initAncilla) ^ 2 =
        ∑ i : Fin n, ((ts i).expectedSqCost (fun _ ↦ E i) initAncilla -
          ((ts i).expectedCost (fun _ ↦ E i) initAncilla) ^ 2)
  | 0, _, _ => by simp [seqTrees, haltConst, expectedSqCost]
  | n + 1, E, ts => by
      have hsq : (seqTrees (n + 1) ts).expectedSqCost E initAncilla =
          (pairTree (ts 0) (seqTrees n fun i ↦ ts i.succ)).expectedSqCost
            (Sum.elim (fun _ ↦ E 0) (fun i ↦ E i.succ)) initAncilla := by
        rw [expectedSqCost_eq_sum, expectedSqCost_eq_sum]
        simp only [seqTrees, queryDepth_mapHOut, queryDepth_mapCOut, queryDepth_mapIdx,
          stepProb_mapHOut, stepProb_mapCOut, stepProb_mapIdx]
        have hcomp : E ∘ Sum.elim (fun _ : Unit ↦ (0 : Fin (n + 1))) Fin.succ =
            Sum.elim (fun _ : Unit ↦ E 0) (fun i : Fin n ↦ E i.succ) := by
          ext (u | i) <;> rfl
        rw [hcomp]
      rw [hsq, expectedSqCost_pairTree _ _ _ _ posSemidef_initAncilla, trace_re_initAncilla,
        one_mul, expectedCost_seqTrees (n + 1), Fin.sum_univ_succ, ← expectedCost_seqTrees n]
      have hih := variance_seqTrees n (fun i ↦ E i.succ) (fun i ↦ ts i.succ)
      rw [Fin.sum_univ_succ]
      linarith

/-- Coordinate-`i` error preservation for `seqTrees n ts`. -/
theorem errorProb_seqTrees_coord [DecidableEq HOut] [Nonempty HOut] :
    ∀ (n : ℕ) (E : Fin n → QuantumChannel QIn QOut)
      (S : Fin n → Set (DensityState HOut × COut))
      (ts : Fin n → QuantumTree Unit QIn QOut HOut COut 1) (i : Fin n),
      (seqTrees n ts).errorProb E
          {p : DensityState (Fin n → HOut) × (Fin n → COut) | (p.1.marginal i, p.2 i) ∈ S i}
          initAncilla =
        (ts i).errorProb (fun _ ↦ E i) (S i) initAncilla
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, E, S, ts, i => by
      simp only [seqTrees]
      rw [errorProb_mapHOut_consReindex n E
          {p : DensityState (Fin (n + 1) → HOut) × (Fin (n + 1) → COut) |
            (p.1.marginal i, p.2 i) ∈ S i} _
          posSemidef_initAncilla,
        errorProb_mapCOut, errorProb_mapIdx]
      have hcomp : E ∘ Sum.elim (fun _ : Unit ↦ (0 : Fin (n + 1))) Fin.succ =
          Sum.elim (fun _ : Unit ↦ E 0) (fun j : Fin n ↦ E j.succ) := by
        ext (u | j) <;> rfl
      rw [hcomp]
      refine Fin.cases ?_ ?_ i
      · exact errorProb_pairTree_fst (fun _ ↦ E 0) (fun j : Fin n ↦ E j.succ) (S 0)
          (fun q₁ q₂ c₁ c₂ ↦ by simp [marginal_consDensityState_zero n q₁ q₂])
          _ _ posSemidef_initAncilla
      · intro k
        rw [errorProb_pairTree_snd (fun _ ↦ E 0) (fun j : Fin n ↦ E j.succ)
            {p : DensityState (Fin n → HOut) × (Fin n → COut) |
              (p.1.marginal k, p.2 k) ∈ S k.succ}
            (fun q₁ q₂ c₁ c₂ ↦ by simp [marginal_consDensityState_succ n q₁ q₂ k])
            _ _ posSemidef_initAncilla,
          trace_re_initAncilla, one_mul,
          errorProb_seqTrees_coord n (fun j ↦ E j.succ) (fun j ↦ S j.succ)
            (fun j ↦ ts j.succ) k]

/-- Joint-error union bound for `seqTrees n ts`. -/
theorem errorProb_seqTrees_joint_le [DecidableEq HOut] [Nonempty HOut] :
    ∀ (n : ℕ) (E : Fin n → QuantumChannel QIn QOut)
      (S : Fin n → Set (DensityState HOut × COut))
      (ts : Fin n → QuantumTree Unit QIn QOut HOut COut 1),
      (seqTrees n ts).errorProb E
          {p : DensityState (Fin n → HOut) × (Fin n → COut) |
            ∀ i : Fin n, (p.1.marginal i, p.2 i) ∈ S i}
          initAncilla ≤
        ∑ i : Fin n, (ts i).errorProb (fun _ ↦ E i) (S i) initAncilla
  | 0, E, S, ts => by
      have huniv : {p : DensityState (Fin 0 → HOut) × (Fin 0 → COut) |
          ∀ i : Fin 0, (p.1.marginal i, p.2 i) ∈ S i} = Set.univ := by
        ext; simp
      rw [huniv, errorProb_univ]
      simp
  | n + 1, E, S, ts => by
      simp only [seqTrees, Fin.sum_univ_succ]
      rw [errorProb_mapHOut_consReindex n E
          {p : DensityState (Fin (n + 1) → HOut) × (Fin (n + 1) → COut) |
            ∀ i : Fin (n + 1), (p.1.marginal i, p.2 i) ∈ S i} _ posSemidef_initAncilla,
        errorProb_mapCOut, errorProb_mapIdx]
      have hcomp : E ∘ Sum.elim (fun _ : Unit ↦ (0 : Fin (n + 1))) Fin.succ =
          Sum.elim (fun _ : Unit ↦ E 0) (fun j : Fin n ↦ E j.succ) := by
        ext (u | j) <;> rfl
      rw [hcomp]
      refine (errorProb_pairTree_and_le (fun _ ↦ E 0) (fun j : Fin n ↦ E j.succ) (S 0)
        {p : DensityState (Fin n → HOut) × (Fin n → COut) |
          ∀ k : Fin n, (p.1.marginal k, p.2 k) ∈ S k.succ}
        (fun q₁ q₂ c₁ c₂ h0 hk j ↦ Fin.cases
          (by simpa [marginal_consDensityState_zero n q₁ q₂] using h0)
          (fun k ↦ by simpa [marginal_consDensityState_succ n q₁ q₂ k] using hk k) j)
        _ _ posSemidef_initAncilla).trans ?_
      rw [trace_re_initAncilla, one_mul]
      linarith [errorProb_seqTrees_joint_le n (fun j ↦ E j.succ) (fun j ↦ S j.succ)
        (fun j ↦ ts j.succ)]

end Seq

end QuantumTree

end Papers.arxiv_2408_15570
