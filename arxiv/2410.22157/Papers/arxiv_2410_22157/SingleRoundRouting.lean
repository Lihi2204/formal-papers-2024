module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Escolà-Farràs, Léo Colisson Palais,
   Florian Speelman, "A quantum cloning game with applications to quantum position
   verification", arXiv:2410.22157, https://arxiv.org/abs/2410.22157, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2025.2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22157.RoutingNoPE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Round CPTP No-Signalling and Proposition 6 Upper Bound (`3/4`)

Formalizes the 1-round local CPTP no-signalling congruence lemmas
(`trace_projRA_applyParallelChannels_congr`, `trace_projRB_applyParallelChannels_congr`) and
**Proposition 6** (`\label{thm:routing_3/4}`, `main.tex:364-366`): in the No-PE model, the 1-round
EPR-purified routing QPV protocol is `3/4`-sound (`eprRouting_single_sound`,
`isAlphaSound_eprRouting_single`).
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-- 1-round CPTP no-signalling on register `B`: for any observable `M` acting on `(R, A)` and the
identity on `B`, the trace pairing against `(applyParallelChannels chA cB).apply ρ` is independent
of Bob's local channel `cB`. -/
theorem trace_projRA_applyParallelChannels_congr
    {E_A E_B J_A J_B : Type*} [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (chA : KrausChannel ((Fin 1 → Bool) × E_A) (Fin 1 → Bool) J_A)
    (cB₁ cB₂ : KrausChannel ((Fin 1 → Bool) × E_B) (Fin 1 → Bool) J_B)
    (ρ : Matrix ((Fin 1 → Bool) × ((Fin 1 → Bool) × E_A) × ((Fin 1 → Bool) × E_B))
      ((Fin 1 → Bool) × ((Fin 1 → Bool) × E_A) × ((Fin 1 → Bool) × E_B)) ℂ) :
    (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        M (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
      (applyParallelChannels chA cB₁).apply ρ).trace =
    (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        M (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
      (applyParallelChannels chA cB₂).apply ρ).trace := by
  have hform : ∀ cB : KrausChannel ((Fin 1 → Bool) × E_B) (Fin 1 → Bool) J_B,
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          M (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
        (applyParallelChannels chA cB).apply ρ).trace =
      ∑ r₁, ∑ a₁, ∑ r₂, ∑ a₂, ∑ jA, ∑ qA₁, ∑ qA₂, ∑ qB,
        M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
          (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB) (r₁, qA₁, qB) * star (chA.kraus jA a₁ qA₁)) := by
    intro cB
    have hinner : ∀ r₁ a₁ b₁ r₂ a₂ b₂ jA jB,
        (∑ r'₂, ∑ qA₁, ∑ qB₁,
          (∑ r'₁, ∑ qA₂, ∑ qB₂,
            (if r₂ = r'₁ then (1 : ℂ) else 0) *
              (chA.kraus jA a₂ qA₂ * cB.kraus jB b₂ qB₂) *
              ρ (r'₁, qA₂, qB₂) (r'₂, qA₁, qB₁)) *
          star ((if r₁ = r'₂ then (1 : ℂ) else 0) *
            (chA.kraus jA a₁ qA₁ * cB.kraus jB b₁ qB₁))) =
        ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
          (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
            star (chA.kraus jA a₁ qA₁)) *
          (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₂ qB₂) := by
      intro r₁ a₁ b₁ r₂ a₂ b₂ jA jB
      rw [Finset.sum_eq_single r₁]
      · have hr2 : ∀ qA₁ qB₁,
            (∑ r'₁, ∑ qA₂, ∑ qB₂,
              (if r₂ = r'₁ then (1 : ℂ) else 0) *
                (chA.kraus jA a₂ qA₂ * cB.kraus jB b₂ qB₂) *
                ρ (r'₁, qA₂, qB₂) (r₁, qA₁, qB₁)) =
            ∑ qA₂, ∑ qB₂,
              chA.kraus jA a₂ qA₂ * cB.kraus jB b₂ qB₂ *
                ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) := fun qA₁ qB₁ => by
          rw [Finset.sum_eq_single r₂]
          · simp only [↓reduceIte, one_mul]
          · intro r' _ hr'
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ qA₁, ∑ qB₁,
            (∑ qA₂, ∑ qB₂,
              chA.kraus jA a₂ qA₂ * cB.kraus jB b₂ qB₂ *
                ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁)) *
            star ((if r₁ = r₁ then (1 : ℂ) else 0) *
              (chA.kraus jA a₁ qA₁ * cB.kraus jB b₁ qB₁)))
        · exact Finset.sum_congr rfl fun qA₁ _ => Finset.sum_congr rfl fun qB₁ _ =>
            congrArg (· * _) (hr2 qA₁ qB₁)
        · simp only [↓reduceIte, one_mul, star_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun qA₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun qA₂ _ => Finset.sum_congr rfl fun qB₁ _ =>
            Finset.sum_congr rfl fun qB₂ _ => by ring
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexpand :
        (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
            M (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
          (applyParallelChannels chA cB).apply ρ).trace =
        ∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂,
          M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) * (if b₁ 0 = b₂ 0 then 1 else 0) *
          ∑ jA, ∑ jB, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
            (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chA.kraus jA a₁ qA₁)) *
            (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₂ qB₂) := by
      rw [KrausChannel.apply_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
        conjTranspose_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Matrix.of_apply]
      congr 1
      rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jB _ => ?_
      have hdef : (default : Unit) = () := rfl
      simp only [hdef, applyParallelChannels_kraus, kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ r'₂, (∑ p, (∑ q, ((if r₂ = q.1 then (1 : ℂ) else 0) *
            (chA.kraus jA a₂ q.2.1 * cB.kraus jB b₂ q.2.2)) * ρ q (r'₂, p)) *
          star ((if r₁ = r'₂ then (1 : ℂ) else 0) *
            (chA.kraus jA a₁ p.1 * cB.kraus jB b₁ p.2))) =
          ∑ qA₁, ∑ qB₁, (∑ r'₁, ∑ qA₂, ∑ qB₂,
            (if r₂ = r'₁ then (1 : ℂ) else 0) *
              (chA.kraus jA a₂ qA₂ * cB.kraus jB b₂ qB₂) *
              ρ (r'₁, qA₂, qB₂) (r'₂, qA₁, qB₁)) *
          star ((if r₁ = r'₂ then (1 : ℂ) else 0) *
            (chA.kraus jA a₁ qA₁ * cB.kraus jB b₁ qB₁)) := fun r'₂ => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun qA₁ _ => Finset.sum_congr rfl fun qB₁ _ => ?_
        congr 1
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r'₁ _ => Fintype.sum_prod_type _
      exact (Finset.sum_congr rfl fun r'₂ _ => h1 r'₂).trans (hinner r₁ a₁ b₁ r₂ a₂ b₂ jA jB)
    rw [hexpand]
    have hb_collapse : ∀ r₁ a₁ b₁ r₂ a₂,
        (∑ b₂ : Fin 1 → Bool,
          M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) * (if b₁ 0 = b₂ 0 then 1 else 0) *
          ∑ jA, ∑ jB, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
            (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chA.kraus jA a₁ qA₁)) *
            (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₂ qB₂)) =
        ∑ jA, ∑ jB, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
          M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
            (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chA.kraus jA a₁ qA₁)) *
            (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₁ qB₂) := by
      intro r₁ a₁ b₁ r₂ a₂
      rw [Finset.sum_eq_single b₁]
      · simp only [↓reduceIte, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jB _ =>
          Finset.sum_congr rfl fun qA₁ _ => Finset.sum_congr rfl fun qA₂ _ =>
          Finset.sum_congr rfl fun qB₁ _ => Finset.sum_congr rfl fun qB₂ _ => by ring
      · intro b₂ _ hb₂
        have hne : b₁ 0 ≠ b₂ 0 := fun h => hb₂ (funext fun i => by fin_cases i; exact h.symm)
        simp [hne]
      · simp
    simp_rw [hb_collapse]
    have hreord :
        (∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ jA, ∑ jB, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
          M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
            (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chA.kraus jA a₁ qA₁)) *
            (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₁ qB₂)) =
        ∑ r₁, ∑ a₁, ∑ r₂, ∑ a₂, ∑ jA, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
          M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
            (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chA.kraus jA a₁ qA₁)) *
            (∑ jB, ∑ b₁, star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₁ qB₂) := by
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
      have hjB : ∀ b₁ r₂ a₂ jA,
          (∑ jB, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂,
            M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
              (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
                star (chA.kraus jA a₁ qA₁)) *
              (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₁ qB₂)) =
          ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂, ∑ jB,
            M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
              (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
                star (chA.kraus jA a₁ qA₁)) *
              (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₁ qB₂) := fun b₁ r₂ a₂ jA => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA₂ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qB₁ _ => Finset.sum_comm
      trans (∑ b₁, ∑ r₂, ∑ a₂, ∑ jA, ∑ qA₁, ∑ qA₂, ∑ qB₁, ∑ qB₂, ∑ jB,
          M (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) *
            (chA.kraus jA a₂ qA₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chA.kraus jA a₁ qA₁)) *
            (star (cB.kraus jB b₁ qB₁) * cB.kraus jB b₁ qB₂))
      · exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun r₂ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun jA _ => hjB b₁ r₂ a₂ jA
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jA _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qB₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qB₂ _ => ?_
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun jB _ => (Finset.mul_sum _ _ _).symm).trans
          (Finset.mul_sum _ _ _).symm
    rw [hreord]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun a₁ _ =>
      Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun qA₁ _ =>
      Finset.sum_congr rfl fun qA₂ _ => Finset.sum_congr rfl fun qB₁ _ => ?_
    rw [Finset.sum_eq_single qB₁]
    · have hcomp := congrFun (congrFun cB.sum_conjTranspose_mul qB₁) qB₁
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
        Matrix.one_apply, ↓reduceIte] at hcomp
      rw [hcomp, mul_one]
    · intro qB₂ _ hne
      have hcomp := congrFun (congrFun cB.sum_conjTranspose_mul qB₁) qB₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
        Matrix.one_apply, Ne.symm hne, ↓reduceIte] at hcomp
      rw [hcomp, mul_zero]
    · simp
  rw [hform cB₁, hform cB₂]

/-- 1-round CPTP no-signalling on register `A`: for any observable `M` acting on `(R, B)` and the
identity on `A`, the trace pairing against `(applyParallelChannels cA chB).apply ρ` is independent
of Alice's local channel `cA`. -/
theorem trace_projRB_applyParallelChannels_congr
    {E_A E_B J_A J_B : Type*} [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (cA₁ cA₂ : KrausChannel ((Fin 1 → Bool) × E_A) (Fin 1 → Bool) J_A)
    (chB : KrausChannel ((Fin 1 → Bool) × E_B) (Fin 1 → Bool) J_B)
    (ρ : Matrix ((Fin 1 → Bool) × ((Fin 1 → Bool) × E_A) × ((Fin 1 → Bool) × E_B))
      ((Fin 1 → Bool) × ((Fin 1 → Bool) × E_A) × ((Fin 1 → Bool) × E_B)) ℂ) :
    (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        (if p.2.1 0 = q.2.1 0 then 1 else 0) * M (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
      (applyParallelChannels cA₁ chB).apply ρ).trace =
    (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        (if p.2.1 0 = q.2.1 0 then 1 else 0) * M (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
      (applyParallelChannels cA₂ chB).apply ρ).trace := by
  have hform : ∀ cA : KrausChannel ((Fin 1 → Bool) × E_A) (Fin 1 → Bool) J_A,
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          (if p.2.1 0 = q.2.1 0 then 1 else 0) * M (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
        (applyParallelChannels cA chB).apply ρ).trace =
      ∑ r₁, ∑ b₁, ∑ r₂, ∑ b₂, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA,
        M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
          (chB.kraus jB b₂ qB₂ * ρ (r₂, qA, qB₂) (r₁, qA, qB₁) * star (chB.kraus jB b₁ qB₁)) := by
    intro cA
    have hinner : ∀ r₁ a₁ b₁ r₂ a₂ b₂ jA jB,
        (∑ r'₂, ∑ qA₁, ∑ qB₁,
          (∑ r'₁, ∑ qA₂, ∑ qB₂,
            (if r₂ = r'₁ then (1 : ℂ) else 0) *
              (cA.kraus jA a₂ qA₂ * chB.kraus jB b₂ qB₂) *
              ρ (r'₁, qA₂, qB₂) (r'₂, qA₁, qB₁)) *
          star ((if r₁ = r'₂ then (1 : ℂ) else 0) *
            (cA.kraus jA a₁ qA₁ * chB.kraus jB b₁ qB₁))) =
        ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
          (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
            star (chB.kraus jB b₁ qB₁)) *
          (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₂ qA₂) := by
      intro r₁ a₁ b₁ r₂ a₂ b₂ jA jB
      rw [Finset.sum_eq_single r₁]
      · have hr2 : ∀ qA₁ qB₁,
            (∑ r'₁, ∑ qA₂, ∑ qB₂,
              (if r₂ = r'₁ then (1 : ℂ) else 0) *
                (cA.kraus jA a₂ qA₂ * chB.kraus jB b₂ qB₂) *
                ρ (r'₁, qA₂, qB₂) (r₁, qA₁, qB₁)) =
            ∑ qA₂, ∑ qB₂,
              cA.kraus jA a₂ qA₂ * chB.kraus jB b₂ qB₂ *
                ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) := fun qA₁ qB₁ => by
          rw [Finset.sum_eq_single r₂]
          · simp only [↓reduceIte, one_mul]
          · intro r' _ hr'
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ qA₁, ∑ qB₁,
            (∑ qA₂, ∑ qB₂,
              cA.kraus jA a₂ qA₂ * chB.kraus jB b₂ qB₂ *
                ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁)) *
            star ((if r₁ = r₁ then (1 : ℂ) else 0) *
              (cA.kraus jA a₁ qA₁ * chB.kraus jB b₁ qB₁)))
        · exact Finset.sum_congr rfl fun qA₁ _ => Finset.sum_congr rfl fun qB₁ _ =>
            congrArg (· * _) (hr2 qA₁ qB₁)
        · simp only [↓reduceIte, one_mul, star_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun qB₁ _ => ?_
          have hsw : ∀ qA₁,
              (∑ qA₂, ∑ qB₂,
                cA.kraus jA a₂ qA₂ * chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
                  (star (chB.kraus jB b₁ qB₁) * star (cA.kraus jA a₁ qA₁))) =
              ∑ qB₂, ∑ qA₂,
                (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
                  star (chB.kraus jB b₁ qB₁)) *
                (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₂ qA₂) := fun qA₁ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun qB₂ _ => Finset.sum_congr rfl fun qA₂ _ => by ring
          exact (Finset.sum_congr rfl fun qA₁ _ => hsw qA₁).trans Finset.sum_comm
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexpand :
        (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
            (if p.2.1 0 = q.2.1 0 then 1 else 0) * M (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
          (applyParallelChannels cA chB).apply ρ).trace =
        ∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂,
          (if a₁ 0 = a₂ 0 then 1 else 0) * M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
          ∑ jA, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
            (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chB.kraus jB b₁ qB₁)) *
            (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₂ qA₂) := by
      rw [KrausChannel.apply_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
        conjTranspose_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Matrix.of_apply]
      congr 1
      rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jB _ => ?_
      have hdef : (default : Unit) = () := rfl
      simp only [hdef, applyParallelChannels_kraus, kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ r'₂, (∑ p, (∑ q, ((if r₂ = q.1 then (1 : ℂ) else 0) *
            (cA.kraus jA a₂ q.2.1 * chB.kraus jB b₂ q.2.2)) * ρ q (r'₂, p)) *
          star ((if r₁ = r'₂ then (1 : ℂ) else 0) *
            (cA.kraus jA a₁ p.1 * chB.kraus jB b₁ p.2))) =
          ∑ qA₁, ∑ qB₁, (∑ r'₁, ∑ qA₂, ∑ qB₂,
            (if r₂ = r'₁ then (1 : ℂ) else 0) *
              (cA.kraus jA a₂ qA₂ * chB.kraus jB b₂ qB₂) *
              ρ (r'₁, qA₂, qB₂) (r'₂, qA₁, qB₁)) *
          star ((if r₁ = r'₂ then (1 : ℂ) else 0) *
            (cA.kraus jA a₁ qA₁ * chB.kraus jB b₁ qB₁)) := fun r'₂ => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun qA₁ _ => Finset.sum_congr rfl fun qB₁ _ => ?_
        congr 1
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r'₁ _ => Fintype.sum_prod_type _
      exact (Finset.sum_congr rfl fun r'₂ _ => h1 r'₂).trans (hinner r₁ a₁ b₁ r₂ a₂ b₂ jA jB)
    rw [hexpand]
    have ha_collapse : ∀ r₁ a₁ b₁ r₂,
        (∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
          (if a₁ 0 = a₂ 0 then 1 else 0) * M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
          ∑ jA, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
            (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chB.kraus jB b₁ qB₁)) *
            (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₂ qA₂)) =
        ∑ b₂, ∑ jA, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
          M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
            (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chB.kraus jB b₁ qB₁)) *
            (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂) := by
      intro r₁ a₁ b₁ r₂
      rw [Finset.sum_eq_single a₁]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        simp only [↓reduceIte, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jB _ =>
          Finset.sum_congr rfl fun qB₁ _ => Finset.sum_congr rfl fun qB₂ _ =>
          Finset.sum_congr rfl fun qA₁ _ => Finset.sum_congr rfl fun qA₂ _ => by ring
      · intro a₂ _ ha₂
        have hne : a₁ 0 ≠ a₂ 0 := fun h => ha₂ (funext fun i => by fin_cases i; exact h.symm)
        exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    trans (∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ b₂, ∑ jA, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
        M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
          (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
            star (chB.kraus jB b₁ qB₁)) *
          (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂))
    · exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun r₂ _ => ha_collapse r₁ a₁ b₁ r₂
    have hreord :
        (∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ b₂, ∑ jA, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
          M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
            (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chB.kraus jB b₁ qB₁)) *
            (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂)) =
        ∑ r₁, ∑ b₁, ∑ r₂, ∑ b₂, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
          M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
            (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chB.kraus jB b₁ qB₁)) *
            (∑ jA, ∑ a₁, star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂) := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      have hjA : ∀ a₁ b₁ r₂ b₂,
          (∑ jA, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂,
            M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
              (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
                star (chB.kraus jB b₁ qB₁)) *
              (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂)) =
          ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂, ∑ jA,
            M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
              (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
                star (chB.kraus jB b₁ qB₁)) *
              (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂) := fun a₁ b₁ r₂ b₂ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jB _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qB₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qB₂ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qA₁ _ => Finset.sum_comm
      trans (∑ a₁, ∑ b₁, ∑ r₂, ∑ b₂, ∑ jB, ∑ qB₁, ∑ qB₂, ∑ qA₁, ∑ qA₂, ∑ jA,
          M (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) *
            (chB.kraus jB b₂ qB₂ * ρ (r₂, qA₂, qB₂) (r₁, qA₁, qB₁) *
              star (chB.kraus jB b₁ qB₁)) *
            (star (cA.kraus jA a₁ qA₁) * cA.kraus jA a₁ qA₂))
      · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun b₂ _ => hjA a₁ b₁ r₂ b₂
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jB _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qB₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qB₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA₂ _ => ?_
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun jA _ => (Finset.mul_sum _ _ _).symm).trans
          (Finset.mul_sum _ _ _).symm
    rw [hreord]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun jB _ => Finset.sum_congr rfl fun qB₁ _ =>
      Finset.sum_congr rfl fun qB₂ _ => Finset.sum_congr rfl fun qA₁ _ => ?_
    rw [Finset.sum_eq_single qA₁]
    · have hcomp := congrFun (congrFun cA.sum_conjTranspose_mul qA₁) qA₁
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
        Matrix.one_apply, ↓reduceIte] at hcomp
      rw [hcomp, mul_one]
    · intro qA₂ _ hne
      have hcomp := congrFun (congrFun cA.sum_conjTranspose_mul qA₁) qA₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
        Matrix.one_apply, Ne.symm hne, ↓reduceIte] at hcomp
      rw [hcomp, mul_zero]
    · simp
  rw [hform cA₁, hform cA₂]

/-- **Proposition 6 upper bound (`\label{thm:routing_3/4}`, `main.tex:364-366`)**:
in the No-PE model, the 1-round EPR-purified routing QPV protocol is `3/4`-sound. -/
theorem eprRouting_single_sound
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack 1 E_A E_B M_BA E_B0 J_0 J_A J_B) :
    eprRoutingAcceptProb atk ≤ 3 / 4 := by
  rw [eprRoutingAcceptProb_eq_parallelQCG2WinProb, parallelQCG2WinProb_eq]
  let S := toParallelQCG2Strategy atk
  let σ := (applyParallelChannels (S.aliceChannel (fun _ => false))
    (S.bobChannel (fun _ => true))).apply S.rho
  have hσ : IsDensityMatrix σ := KrausChannel.apply_isDensityMatrix _ S.isDensityMatrix_rho
  have hP0 : parallelBellProj 1 (fun _ => false) =
      Matrix.of fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        pureState Cslib.Quantum.bell (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) *
          (if p.2.2 0 = q.2.2 0 then 1 else 0) := by
    ext p q
    simp [parallelBellProj_apply, coordBellProj_apply]
  have hP1 : parallelBellProj 1 (fun _ => true) =
      Matrix.of fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        (if p.2.1 0 = q.2.1 0 then 1 else 0) *
          pureState Cslib.Quantum.bell (p.1 0, p.2.2 0) (q.1 0, q.2.2 0) := by
    ext p q
    simp [parallelBellProj_apply, coordBellProj_apply]
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => funext fun i => by fin_cases i; rfl,
      right_inv := fun _ => rfl }
  have hsumX :
      (∑ x : Fin 1 → Bool, (parallelBellProj 1 x *
        (applyParallelChannels (S.aliceChannel x) (S.bobChannel x)).apply S.rho).trace.re) =
      (parallelBellProj 1 (fun _ => false) *
        (applyParallelChannels (S.aliceChannel (fun _ => false))
          (S.bobChannel (fun _ => false))).apply S.rho).trace.re +
      (parallelBellProj 1 (fun _ => true) *
        (applyParallelChannels (S.aliceChannel (fun _ => true))
          (S.bobChannel (fun _ => true))).apply S.rho).trace.re := by
    rw [Fintype.sum_equiv e1 _ (fun b : Bool =>
      (parallelBellProj 1 (fun _ => b) *
        (applyParallelChannels (S.aliceChannel (fun _ => b))
          (S.bobChannel (fun _ => b))).apply S.rho).trace.re) (fun x => by
        have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by fin_cases i; rfl
        simp only [e1, Equiv.coe_fn_mk, hx]),
      Fintype.sum_bool, add_comm]
  have hcoll0 :
      (parallelBellProj 1 (fun _ => false) *
        (applyParallelChannels (S.aliceChannel (fun _ => false))
          (S.bobChannel (fun _ => false))).apply S.rho).trace =
      (parallelBellProj 1 (fun _ => false) * σ).trace := by
    rw [hP0]
    exact trace_projRA_applyParallelChannels_congr (pureState Cslib.Quantum.bell)
      (S.aliceChannel (fun _ => false)) (S.bobChannel (fun _ => false))
      (S.bobChannel (fun _ => true)) S.rho
  have hcoll1 :
      (parallelBellProj 1 (fun _ => true) *
        (applyParallelChannels (S.aliceChannel (fun _ => true))
          (S.bobChannel (fun _ => true))).apply S.rho).trace =
      (parallelBellProj 1 (fun _ => true) * σ).trace := by
    rw [hP1]
    exact trace_projRB_applyParallelChannels_congr (pureState Cslib.Quantum.bell)
      (S.aliceChannel (fun _ => true)) (S.aliceChannel (fun _ => false))
      (S.bobChannel (fun _ => true)) S.rho
  let eOut : ((Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) ≃ (Bool × (Fin 2 → Bool)) :=
    { toFun := fun p => (p.1 0, fun i => if i = 0 then p.2.1 0 else p.2.2 0)
      invFun := fun q => (fun _ => q.1, fun _ => q.2 0, fun _ => q.2 1)
      left_inv := fun ⟨r, a, b⟩ => Prod.ext (funext fun k => by fin_cases k; rfl)
        (Prod.ext (funext fun k => by fin_cases k; rfl) (funext fun k => by fin_cases k; rfl))
      right_inv := fun ⟨r, p⟩ => Prod.ext rfl (funext fun i => by fin_cases i <;> rfl) }
  let σ2 : Matrix (Bool × (Fin 2 → Bool)) (Bool × (Fin 2 → Bool)) ℂ := Matrix.reindex eOut eOut σ
  have hσ2 : IsDensityMatrix σ2 := by
    refine ⟨hσ.posSemidef.submatrix _, ?_⟩
    have htr : σ2.trace = σ.trace := Fintype.sum_equiv eOut.symm _ _ fun _ => rfl
    rw [htr, hσ.trace_eq_one]
  have hcomb :
      (parallelBellProj 1 (fun _ => false) * σ).trace +
        (parallelBellProj 1 (fun _ => true) * σ).trace =
      (psiQCGSumOp 2 Cslib.Quantum.bell * σ2).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv eOut _ _ fun p => ?_
    refine Fintype.sum_equiv eOut _ _ fun q => ?_
    have hentry :
        (parallelBellProj 1 (fun _ => false) + parallelBellProj 1 (fun _ => true)) p q =
        psiQCGSumOp 2 Cslib.Quantum.bell (eOut p) (eOut q) := by
      rw [Matrix.add_apply, hP0, hP1, psiQCGSumOp_eq, Matrix.sum_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, psiPartyProj_apply, eOut, Equiv.coe_fn_mk, ↓reduceIte,
        Fin.one_eq_zero_iff]
      have h0 : (∀ i : Fin 2, i ≠ 0 →
          (if i = 0 then p.2.1 0 else p.2.2 0) = (if i = 0 then q.2.1 0 else q.2.2 0)) ↔
          p.2.2 0 = q.2.2 0 := by
        constructor
        · intro h; simpa using h 1 (by decide)
        · intro h i hi; fin_cases i
          · exact (hi rfl).elim
          · simpa using h
      have h1 : (∀ i : Fin 2, i ≠ 1 →
          (if i = 0 then p.2.1 0 else p.2.2 0) = (if i = 0 then q.2.1 0 else q.2.2 0)) ↔
          p.2.1 0 = q.2.1 0 := by
        constructor
        · intro h; simpa using h 0 (by decide)
        · intro h i hi; fin_cases i
          · simpa using h
          · exact (hi rfl).elim
      by_cases hb : p.2.2 0 = q.2.2 0 <;> by_cases ha : p.2.1 0 = q.2.1 0 <;>
        simp [hb, ha, h0, h1]
    simp only [σ2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hentry]
  rw [show (1 / (2 : ℝ) ^ 1) = (1 / 2 : ℝ) by norm_num, hsumX, hcoll0, hcoll1]
  have hre : (parallelBellProj 1 (fun _ => false) * σ).trace.re +
      (parallelBellProj 1 (fun _ => true) * σ).trace.re =
      (psiQCGSumOp 2 Cslib.Quantum.bell * σ2).trace.re := by
    rw [← Complex.add_re, hcomb]
  rw [hre]
  have hle := re_trace_mul_le_l2_opNorm (psiQCGSumOp 2 Cslib.Quantum.bell) hσ2
  rw [l2_opNorm_qcgSumOp_eq (by norm_num : 0 < 2)] at hle
  norm_num at hle
  linarith

/-- Bundled Definition-5 form of Proposition 6. -/
theorem isAlphaSound_eprRouting_single :
    IsAlphaSound (fun m : RoutingNoPEModel 1 => eprRoutingAcceptProb m.attack) (3 / 4) :=
  isAlphaSound_iff.mpr fun m => eprRouting_single_sound m.attack

end Papers.arxiv_2410_22157
