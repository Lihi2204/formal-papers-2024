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

public import Papers.arxiv_2410_22157.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `k`-Party Quantum Cloning Game (`QCG_k` and `Ψ-QCG_k`)

Formalizes Definition 1 (`\label{def:kpartyQCG}`, `main.tex:248-273`), Theorem 2
(`\label{thm:w_k_parties_EPR}`, `main.tex:274-288`), and Theorem 3 (`\label{thm:bound_k_parties}`,
`main.tex:290-296`) of arXiv:2410.22157:

- `PsiQCGStrategy`, `psiQCGWinProb`, `psiQCGOptimalWinProb`: general `k`-party quantum cloning
  game with an arbitrary target pure state `|Ψ⟩` on `R × P` and arbitrary finite-dimensional
  auxiliary registers `E i` and local CPTP channels `channel x i`.
- `psiQCG_winProb_le` and `psiQCG_optimalWinProb_eq` (Theorem 3):
  `ω*(Ψ-QCG_k) = (1 / k) * ‖∑ x, |Ψ⟩⟨Ψ|_{R P_x} ⊗ I_{P_{≠ x}}‖`.
- `optimalCloningState` (`\label{eq:optimal_strategy}`, `main.tex:282`), `qcg_optimalWinProb_eq`
  (Theorem 2): `ω*(QCG_k) = 1 / 2 + 1 / (2 * k)` for all `k > 0`, with `ω*(QCG_2) = 3 / 4`,
  `ω*(QCG_k) → 1 / 2` as `k → ∞`, and the product state `|0⟩_R |0...0⟩` attaining `1 / 2`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-! ### Target projector and product channel on `k` parties -/

/-- Coordinate equivalence separating party `x` from the remaining `k - 1` parties. -/
def splitPartyEquiv (k : ℕ) (x : Fin k) (R P : Type*) :
    R × (Fin k → P) ≃ (R × P) × ({ i : Fin k // i ≠ x } → P) where
  toFun rp := ((rp.1, rp.2 x), fun j => rp.2 j.1)
  invFun q := (q.1.1, fun i => if h : i = x then q.1.2 else q.2 ⟨i, h⟩)
  left_inv rp := Prod.ext rfl (funext fun i => by
    by_cases h : i = x
    · subst h; simp
    · simp [h])
  right_inv q := Prod.ext (Prod.ext rfl (by simp)) (funext fun j => by simp [j.2])

section TargetProjector

variable {R P : Type*}

/-- The winning projector `|Ψ⟩⟨Ψ|_{R P_x} ⊗ I_{P_{≠ x}}` for party `x : Fin k`. -/
noncomputable def psiPartyProj [DecidableEq P] (k : ℕ) (x : Fin k)
    (Ψ : EuclideanSpace ℂ (R × P)) :
    Matrix (R × (Fin k → P)) (R × (Fin k → P)) ℂ :=
  Matrix.of fun a b =>
    if ∀ i : Fin k, i ≠ x → a.2 i = b.2 i then pureState Ψ (a.1, a.2 x) (b.1, b.2 x) else 0

theorem psiPartyProj_apply [DecidableEq P] (k : ℕ) (x : Fin k)
    (Ψ : EuclideanSpace ℂ (R × P)) (a b : R × (Fin k → P)) :
    psiPartyProj k x Ψ a b =
      if ∀ i : Fin k, i ≠ x → a.2 i = b.2 i then
        pureState Ψ (a.1, a.2 x) (b.1, b.2 x)
      else 0 := by
  rfl

theorem psiPartyProj_eq_reindex [DecidableEq P] (k : ℕ) (x : Fin k)
    (Ψ : EuclideanSpace ℂ (R × P)) :
    psiPartyProj k x Ψ =
      Matrix.reindex (splitPartyEquiv k x R P).symm (splitPartyEquiv k x R P).symm
        (pureState Ψ ⊗ₖ (1 : Matrix ({ i : Fin k // i ≠ x } → P)
          ({ i : Fin k // i ≠ x } → P) ℂ)) := by
  ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
  simp only [psiPartyProj, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, splitPartyEquiv, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  have hiff : (fun j : { i : Fin k // i ≠ x } => p₁ j.1) =
      (fun j : { i : Fin k // i ≠ x } => p₂ j.1) ↔ ∀ i : Fin k, i ≠ x → p₁ i = p₂ i := by
    constructor
    · intro h i hi; exact congrFun h ⟨i, hi⟩
    · intro h; funext j; exact h j.1 j.2
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mpr h1) h2
  · exact absurd (hiff.mp h3) h1
  · rfl

/-- For a unit target state `Ψ`, `psiPartyProj k x Ψ` is an orthogonal projector. -/
theorem isOrthProj_psiPartyProj [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (k : ℕ) (x : Fin k) {Ψ : EuclideanSpace ℂ (R × P)}
    (hΨ : ‖Ψ‖ = 1) : IsOrthProj (psiPartyProj k x Ψ) := by
  rw [psiPartyProj_eq_reindex]
  exact ((IsOrthProj.pureState_of_norm_eq_one hΨ).kronecker IsOrthProj.one).reindex _

/-- `psiPartyProj k x Ψ` is positive semidefinite for every vector `Ψ`. -/
theorem posSemidef_psiPartyProj [DecidableEq P] (k : ℕ) (x : Fin k)
    (Ψ : EuclideanSpace ℂ (R × P)) :
    (psiPartyProj k x Ψ).PosSemidef := by
  rw [psiPartyProj_eq_reindex]
  exact ((posSemidef_pureState Ψ).kronecker Matrix.PosSemidef.one).submatrix _

/-- The sum of winning projectors `∑ x ∈ [k], |Ψ⟩⟨Ψ|_{R P_x} ⊗ I_{P_{≠ x}}` (`main.tex:293`). -/
noncomputable def psiQCGSumOp [DecidableEq P] (k : ℕ) (Ψ : EuclideanSpace ℂ (R × P)) :
    Matrix (R × (Fin k → P)) (R × (Fin k → P)) ℂ :=
  ∑ x : Fin k, psiPartyProj k x Ψ

theorem psiQCGSumOp_eq [DecidableEq P] (k : ℕ) (Ψ : EuclideanSpace ℂ (R × P)) :
    psiQCGSumOp k Ψ = ∑ x : Fin k, psiPartyProj k x Ψ := by
  rfl

theorem posSemidef_psiQCGSumOp [DecidableEq P] (k : ℕ) (Ψ : EuclideanSpace ℂ (R × P)) :
    (psiQCGSumOp k Ψ).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ => posSemidef_psiPartyProj k x Ψ

/-- The product CPTP channel `I_R ⊗ ⨂_{i : Fin k} ch i` mapping
`R × (∀ i, P × E i)` to `R × (Fin k → P)`. -/
def applyPartyChannels [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    {k : ℕ} {E J : Fin k → Type*}
    [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (E i)]
    (ch : (i : Fin k) → KrausChannel (P × E i) P (J i)) :
    KrausChannel (R × (∀ i : Fin k, P × E i)) (R × (Fin k → P)) (∀ i : Fin k, J i) where
  kraus j := Matrix.of fun a b =>
    if a.1 = b.1 then ∏ i : Fin k, (ch i).kraus (j i) (a.2 i) (b.2 i) else 0
  sum_conjTranspose_mul := by
    ext ⟨r₁, pe₁⟩ ⟨r₂, pe₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [true_and]
      have hterm : ∀ j : ∀ i : Fin k, J i,
          ∑ q : R × (Fin k → P),
            star (if q.1 = r₁ then ∏ i : Fin k, (ch i).kraus (j i) (q.2 i) (pe₁ i) else 0) *
              (if q.1 = r₁ then ∏ i : Fin k, (ch i).kraus (j i) (q.2 i) (pe₂ i) else 0) =
          ∑ p' : Fin k → P,
            ∏ i : Fin k, star ((ch i).kraus (j i) (p' i) (pe₁ i)) *
              (ch i).kraus (j i) (p' i) (pe₂ i) := by
        intro j
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · refine Finset.sum_congr rfl fun p' _ => ?_
          simp [Finset.prod_mul_distrib]
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
        · simp
      simp_rw [hterm]
      have hswap : ∑ j : ∀ i : Fin k, J i, ∑ p' : Fin k → P,
            ∏ i : Fin k, star ((ch i).kraus (j i) (p' i) (pe₁ i)) *
              (ch i).kraus (j i) (p' i) (pe₂ i) =
          ∏ i : Fin k, ∑ a : J i, ∑ p : P,
            star ((ch i).kraus a p (pe₁ i)) * (ch i).kraus a p (pe₂ i) := by
        have h1 : ∀ j : ∀ i : Fin k, J i,
            (∑ p' : Fin k → P, ∏ i : Fin k,
              star ((ch i).kraus (j i) (p' i) (pe₁ i)) * (ch i).kraus (j i) (p' i) (pe₂ i)) =
            ∏ i : Fin k, ∑ p : P,
              star ((ch i).kraus (j i) p (pe₁ i)) * (ch i).kraus (j i) p (pe₂ i) := fun j =>
          (Fintype.prod_sum (fun i (p : P) =>
            star ((ch i).kraus (j i) p (pe₁ i)) * (ch i).kraus (j i) p (pe₂ i))).symm
        simp_rw [h1]
        exact (Fintype.prod_sum (fun i (a : J i) =>
          ∑ p : P, star ((ch i).kraus a p (pe₁ i)) * (ch i).kraus a p (pe₂ i))).symm
      rw [hswap]
      have hfactor : ∀ i : Fin k,
          (∑ a : J i, ∑ p : P, star ((ch i).kraus a p (pe₁ i)) * (ch i).kraus a p (pe₂ i)) =
            if pe₁ i = pe₂ i then 1 else 0 := by
        intro i
        have hcomp := congrFun (congrFun (ch i).sum_conjTranspose_mul (pe₁ i)) (pe₂ i)
        simpa [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
          hcomp
      simp_rw [hfactor]
      by_cases hpe : pe₁ = pe₂
      · subst hpe; simp
      · simp only [hpe, ↓reduceIte]
        have hex : ∃ i : Fin k, pe₁ i ≠ pe₂ i := by
          by_contra hall
          push Not at hall
          exact hpe (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    · have hneq : ¬(r₁ = r₂ ∧ pe₁ = pe₂) := fun h => hr h.1
      simp only [hneq, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun p' _ => ?_
      by_cases hr1 : r' = r₁
      · subst hr1; simp [hr]
      · simp [hr1]

/-- **No-signalling channel collapse**: the trace pairing against `psiPartyProj k x Ψ` depends
only on party `x`'s channel `ch x`, not on the channels `ch i` (`i ≠ x`) of the other parties. -/
theorem trace_psiPartyProj_applyPartyChannels_congr [Fintype R] [Fintype P] [DecidableEq R]
    [DecidableEq P] {k : ℕ} {E J : Fin k → Type*}
    [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (E i)]
    (x : Fin k) (Ψ : EuclideanSpace ℂ (R × P))
    (ch₁ ch₂ : (i : Fin k) → KrausChannel (P × E i) P (J i))
    (hx : ch₁ x = ch₂ x)
    (ρ : Matrix (R × (∀ i : Fin k, P × E i)) (R × (∀ i : Fin k, P × E i)) ℂ) :
    (psiPartyProj k x Ψ * (applyPartyChannels ch₁).apply ρ).trace =
      (psiPartyProj k x Ψ * (applyPartyChannels ch₂).apply ρ).trace := by
  have hformula : ∀ (ch : (i : Fin k) → KrausChannel (P × E i) P (J i)),
      (psiPartyProj k x Ψ * (applyPartyChannels ch).apply ρ).trace =
        ∑ r₁ : R, ∑ r₂ : R, ∑ pe₁ : (∀ i : Fin k, P × E i), ∑ pe₂ : (∀ i : Fin k, P × E i),
          (if ∀ i : Fin k, i ≠ x → pe₁ i = pe₂ i then
            (∑ p₁ : P, ∑ p₂ : P, ∑ a : J x,
              pureState Ψ (r₁, p₁) (r₂, p₂) *
                (ch x).kraus a p₂ (pe₂ x) * star ((ch x).kraus a p₁ (pe₁ x))) *
              ρ (r₂, pe₂) (r₁, pe₁)
          else 0) := by
    intro ch
    rw [KrausChannel.apply_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
      applyPartyChannels, conjTranspose_apply, Matrix.of_apply, psiPartyProj]
    have hinner : ∀ (r₁ : R) (p₁ : Fin k → P) (r₂ : R) (p₂ : Fin k → P) (j : ∀ i : Fin k, J i),
        (∑ b : R × (∀ i : Fin k, P × E i),
          (∑ a : R × (∀ i : Fin k, P × E i),
            (if r₂ = a.1 then ∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (a.2 i) else 0) * ρ a b) *
          star (if r₁ = b.1 then ∏ i : Fin k, (ch i).kraus (j i) (p₁ i) (b.2 i) else 0)) =
        ∑ pe₂ : (∀ i : Fin k, P × E i), ∑ pe₁ : (∀ i : Fin k, P × E i),
          ρ (r₂, pe₂) (r₁, pe₁) *
            ∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (pe₂ i) *
              star ((ch i).kraus (j i) (p₁ i) (pe₁ i)) := by
      intro r₁ p₁ r₂ p₂ j
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pe₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun pe₂ _ => ?_
          simp only [↓reduceIte, Finset.prod_mul_distrib, star_prod]
          ring
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
        · simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    calc
      ∑ q₁ : R × (Fin k → P), ∑ q₂ : R × (Fin k → P),
          (if ∀ i : Fin k, i ≠ x → q₁.2 i = q₂.2 i then pureState Ψ (q₁.1, q₁.2 x) (q₂.1, q₂.2 x)
            else 0) *
          ∑ j : ∀ i : Fin k, J i,
            ∑ b : R × (∀ i : Fin k, P × E i),
              (∑ a : R × (∀ i : Fin k, P × E i),
                (if q₂.1 = a.1 then ∏ i : Fin k, (ch i).kraus (j i) (q₂.2 i) (a.2 i) else 0) *
                  ρ a b) *
              star (if q₁.1 = b.1 then ∏ i : Fin k, (ch i).kraus (j i) (q₁.2 i) (b.2 i) else 0)
          = ∑ r₁ : R, ∑ p₁ : Fin k → P, ∑ r₂ : R, ∑ p₂ : Fin k → P,
              (if ∀ i : Fin k, i ≠ x → p₁ i = p₂ i then pureState Ψ (r₁, p₁ x) (r₂, p₂ x) else 0) *
              ∑ j : ∀ i : Fin k, J i, ∑ pe₂ : (∀ i : Fin k, P × E i),
                ∑ pe₁ : (∀ i : Fin k, P × E i),
                ρ (r₂, pe₂) (r₁, pe₁) *
                  ∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (pe₂ i) *
                    star ((ch i).kraus (j i) (p₁ i) (pe₁ i)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun p₂ _ => ?_
            congr 1
            exact Finset.sum_congr rfl fun j _ => hinner r₁ p₁ r₂ p₂ j
      _ = ∑ r₁ : R, ∑ r₂ : R, ∑ pe₁ : (∀ i : Fin k, P × E i), ∑ pe₂ : (∀ i : Fin k, P × E i),
            (∑ p₁ : Fin k → P, ∑ p₂ : Fin k → P, ∑ j : ∀ i : Fin k, J i,
              (if ∀ i : Fin k, i ≠ x → p₁ i = p₂ i then pureState Ψ (r₁, p₁ x) (r₂, p₂ x) else 0) *
              ∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (pe₂ i) *
                star ((ch i).kraus (j i) (p₁ i) (pe₁ i))) * ρ (r₂, pe₂) (r₁, pe₁) := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            let g (p₁ p₂ : Fin k → P) (j : ∀ i : Fin k, J i)
                (pe₁ pe₂ : ∀ i : Fin k, P × E i) : ℂ :=
              (if ∀ i : Fin k, i ≠ x → p₁ i = p₂ i then pureState Ψ (r₁, p₁ x) (r₂, p₂ x) else 0) *
              (∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (pe₂ i) *
                star ((ch i).kraus (j i) (p₁ i) (pe₁ i))) * ρ (r₂, pe₂) (r₁, pe₁)
            trans ∑ p₁, ∑ p₂, ∑ j, ∑ pe₁, ∑ pe₂, g p₁ p₂ j pe₁ pe₂
            · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun pe₁ _ => Finset.sum_congr rfl fun pe₂ _ => by
                simp only [g]; ring
            · change (∑ p₁, ∑ p₂, ∑ j, ∑ pe₁, ∑ pe₂, g p₁ p₂ j pe₁ pe₂) =
                ∑ pe₁, ∑ pe₂, ∑ p₁, ∑ p₂, ∑ j, g p₁ p₂ j pe₁ pe₂
              have hstep1 : (∑ p₁, ∑ p₂, ∑ j, ∑ pe₁, ∑ pe₂, g p₁ p₂ j pe₁ pe₂) =
                  ∑ pe₁, ∑ p₁, ∑ p₂, ∑ j, ∑ pe₂, g p₁ p₂ j pe₁ pe₂ := by
                calc
                  ∑ p₁, ∑ p₂, ∑ j, ∑ pe₁, ∑ pe₂, g p₁ p₂ j pe₁ pe₂
                      = ∑ p₁, ∑ p₂, ∑ pe₁, ∑ j, ∑ pe₂, g p₁ p₂ j pe₁ pe₂ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_comm
                  _ = ∑ p₁, ∑ pe₁, ∑ p₂, ∑ j, ∑ pe₂, g p₁ p₂ j pe₁ pe₂ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ pe₁, ∑ p₁, ∑ p₂, ∑ j, ∑ pe₂, g p₁ p₂ j pe₁ pe₂ := Finset.sum_comm
              rw [hstep1]
              refine Finset.sum_congr rfl fun pe₁ _ => ?_
              calc
                ∑ p₁, ∑ p₂, ∑ j, ∑ pe₂, g p₁ p₂ j pe₁ pe₂
                    = ∑ p₁, ∑ p₂, ∑ pe₂, ∑ j, g p₁ p₂ j pe₁ pe₂ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_comm
                _ = ∑ p₁, ∑ pe₂, ∑ p₂, ∑ j, g p₁ p₂ j pe₁ pe₂ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ pe₂, ∑ p₁, ∑ p₂, ∑ j, g p₁ p₂ j pe₁ pe₂ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
              Finset.sum_congr rfl fun pe₁ _ => Finset.sum_congr rfl fun pe₂ _ => ?_
            let eP : (Fin k → P) ≃ P × ({ i : Fin k // i ≠ x } → P) :=
              { toFun := fun p => (p x, fun j => p j.1)
                invFun := fun q i => if h : i = x then q.1 else q.2 ⟨i, h⟩
                left_inv := fun p => funext fun i => by by_cases h : i = x <;> simp [h]
                right_inv := fun q => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
            let eJ : (∀ i : Fin k, J i) ≃ J x × (∀ j : { i : Fin k // i ≠ x }, J j.1) :=
              { toFun := fun f => (f x, fun j => f j.1)
                invFun := fun q i => if h : i = x then h ▸ q.1 else q.2 ⟨i, h⟩
                left_inv := fun f => funext fun i => by
                  by_cases h : i = x
                  · subst h; simp
                  · simp [h]
                right_inv := fun q => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
            have hprod : ∀ (p₁ p₂ : Fin k → P) (j : ∀ i : Fin k, J i),
                (∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (pe₂ i) *
                  star ((ch i).kraus (j i) (p₁ i) (pe₁ i))) =
                ((ch x).kraus (j x) (p₂ x) (pe₂ x) * star ((ch x).kraus (j x) (p₁ x) (pe₁ x))) *
                  ∏ i : { i : Fin k // i ≠ x },
                    (ch i.1).kraus (j i.1) (p₂ i.1) (pe₂ i.1) *
                      star ((ch i.1).kraus (j i.1) (p₁ i.1) (pe₁ i.1)) := by
              intro p₁ p₂ j
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
              congr 1
              refine (Finset.prod_nbij Subtype.val ?_ ?_ ?_ ?_).symm
              · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro i hi
                exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            have hsum_split :
                (∑ p₁ : Fin k → P, ∑ p₂ : Fin k → P, ∑ j : ∀ i : Fin k, J i,
                  (if ∀ i : Fin k, i ≠ x → p₁ i = p₂ i then pureState Ψ (r₁, p₁ x) (r₂, p₂ x)
                    else 0) *
                  ∏ i : Fin k, (ch i).kraus (j i) (p₂ i) (pe₂ i) *
                    star ((ch i).kraus (j i) (p₁ i) (pe₁ i))) =
                (∑ p₁ : P, ∑ p₂ : P, ∑ a : J x,
                  pureState Ψ (r₁, p₁) (r₂, p₂) *
                    (ch x).kraus a p₂ (pe₂ x) * star ((ch x).kraus a p₁ (pe₁ x))) *
                (∏ i : { i : Fin k // i ≠ x },
                  if pe₁ i.1 = pe₂ i.1 then (1 : ℂ) else 0) := by
              rw [Fintype.sum_equiv eP _ (fun q₁ =>
                ∑ q₂ : P × ({ i : Fin k // i ≠ x } → P),
                ∑ jj : J x × (∀ j : { i : Fin k // i ≠ x }, J j.1),
                  (if q₁.2 = q₂.2 then pureState Ψ (r₁, q₁.1) (r₂, q₂.1) else 0) *
                  (((ch x).kraus jj.1 q₂.1 (pe₂ x) * star ((ch x).kraus jj.1 q₁.1 (pe₁ x))) *
                    ∏ i : { i : Fin k // i ≠ x },
                      (ch i.1).kraus (jj.2 i) (q₂.2 i) (pe₂ i.1) *
                        star ((ch i.1).kraus (jj.2 i) (q₁.2 i) (pe₁ i.1))))]
              · simp_rw [Fintype.sum_prod_type]
                have hinner2 :
                    (∑ q₁_1 : P, ∑ q₁_2 : { i : Fin k // i ≠ x } → P,
                      ∑ q₂_1 : P, ∑ q₂_2 : { i : Fin k // i ≠ x } → P,
                      ∑ a : J x, ∑ jj : (∀ j : { i : Fin k // i ≠ x }, J j.1),
                        (if q₁_2 = q₂_2 then pureState Ψ (r₁, q₁_1) (r₂, q₂_1) else 0) *
                        (((ch x).kraus a q₂_1 (pe₂ x) * star ((ch x).kraus a q₁_1 (pe₁ x))) *
                          ∏ i : { i : Fin k // i ≠ x },
                            (ch i.1).kraus (jj i) (q₂_2 i) (pe₂ i.1) *
                              star ((ch i.1).kraus (jj i) (q₁_2 i) (pe₁ i.1)))) =
                    (∑ q₁_1 : P, ∑ q₂_1 : P, ∑ a : J x,
                      pureState Ψ (r₁, q₁_1) (r₂, q₂_1) *
                        ((ch x).kraus a q₂_1 (pe₂ x) * star ((ch x).kraus a q₁_1 (pe₁ x)))) *
                    (∑ q₁_2 : { i : Fin k // i ≠ x } → P,
                      ∑ jj : (∀ j : { i : Fin k // i ≠ x }, J j.1),
                        ∏ i : { i : Fin k // i ≠ x },
                          (ch i.1).kraus (jj i) (q₁_2 i) (pe₂ i.1) *
                            star ((ch i.1).kraus (jj i) (q₁_2 i) (pe₁ i.1))) := by
                  have hcollapse : ∀ (q₁_1 : P) (q₁_2 : { i : Fin k // i ≠ x } → P) (q₂_1 : P),
                      (∑ q₂_2 : { i : Fin k // i ≠ x } → P,
                        ∑ a : J x, ∑ jj : (∀ j : { i : Fin k // i ≠ x }, J j.1),
                          (if q₁_2 = q₂_2 then pureState Ψ (r₁, q₁_1) (r₂, q₂_1) else 0) *
                          (((ch x).kraus a q₂_1 (pe₂ x) * star ((ch x).kraus a q₁_1 (pe₁ x))) *
                            ∏ i : { i : Fin k // i ≠ x },
                              (ch i.1).kraus (jj i) (q₂_2 i) (pe₂ i.1) *
                                star ((ch i.1).kraus (jj i) (q₁_2 i) (pe₁ i.1)))) =
                      (∑ a : J x,
                        pureState Ψ (r₁, q₁_1) (r₂, q₂_1) *
                          ((ch x).kraus a q₂_1 (pe₂ x) * star ((ch x).kraus a q₁_1 (pe₁ x)))) *
                      (∑ jj : (∀ j : { i : Fin k // i ≠ x }, J j.1),
                        ∏ i : { i : Fin k // i ≠ x },
                          (ch i.1).kraus (jj i) (q₁_2 i) (pe₂ i.1) *
                            star ((ch i.1).kraus (jj i) (q₁_2 i) (pe₁ i.1))) := by
                    intro q₁_1 q₁_2 q₂_1
                    rw [Finset.sum_eq_single q₁_2]
                    · rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun jj _ => by simp only [↓reduceIte]; ring
                    · intro q₂_2 _ hne
                      exact Finset.sum_eq_zero fun _ _ =>
                        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
                    · simp
                  simp_rw [hcollapse]
                  simp only [← Finset.sum_mul, ← Finset.mul_sum]
                rw [hinner2]
                congr 1
                · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                    Finset.sum_congr rfl fun a _ => by ring
                · have hrest :
                      (∑ q₁_2 : { i : Fin k // i ≠ x } → P,
                        ∑ jj : (∀ j : { i : Fin k // i ≠ x }, J j.1),
                          ∏ i : { i : Fin k // i ≠ x },
                            (ch i.1).kraus (jj i) (q₁_2 i) (pe₂ i.1) *
                              star ((ch i.1).kraus (jj i) (q₁_2 i) (pe₁ i.1))) =
                      ∏ i : { i : Fin k // i ≠ x },
                        ∑ p : P, ∑ a : J i.1,
                          (ch i.1).kraus a p (pe₂ i.1) * star ((ch i.1).kraus a p (pe₁ i.1)) := by
                    have h1 : ∀ q₁_2 : { i : Fin k // i ≠ x } → P,
                        (∑ jj : (∀ j : { i : Fin k // i ≠ x }, J j.1),
                          ∏ i : { i : Fin k // i ≠ x },
                            (ch i.1).kraus (jj i) (q₁_2 i) (pe₂ i.1) *
                              star ((ch i.1).kraus (jj i) (q₁_2 i) (pe₁ i.1))) =
                        ∏ i : { i : Fin k // i ≠ x }, ∑ a : J i.1,
                          (ch i.1).kraus a (q₁_2 i) (pe₂ i.1) *
                            star ((ch i.1).kraus a (q₁_2 i) (pe₁ i.1)) := fun q₁_2 =>
                      (Fintype.prod_sum (fun (i : { i : Fin k // i ≠ x }) (a : J i.1) =>
                        (ch i.1).kraus a (q₁_2 i) (pe₂ i.1) *
                          star ((ch i.1).kraus a (q₁_2 i) (pe₁ i.1)))).symm
                    simp_rw [h1]
                    exact (Fintype.prod_sum (fun (i : { i : Fin k // i ≠ x }) (p : P) =>
                      ∑ a : J i.1, (ch i.1).kraus a p (pe₂ i.1) *
                        star ((ch i.1).kraus a p (pe₁ i.1)))).symm
                  rw [hrest]
                  refine Finset.prod_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
                  have hcomp := congrFun (congrFun (ch i.1).sum_conjTranspose_mul (pe₁ i.1))
                    (pe₂ i.1)
                  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
                    Matrix.one_apply] at hcomp
                  simpa [mul_comm] using hcomp
              · intro p₁
                refine Fintype.sum_equiv eP _ _ fun p₂ => ?_
                refine Fintype.sum_equiv eJ _ _ fun j => ?_
                rw [hprod p₁ p₂ j]
                congr 1
                have hiff : (∀ i : Fin k, i ≠ x → p₁ i = p₂ i) ↔ (eP p₁).2 = (eP p₂).2 := by
                  constructor
                  · intro h; funext ⟨i, hi⟩; exact h i hi
                  · intro h i hi; exact congrFun h ⟨i, hi⟩
                simp only [hiff]
                rfl
            rw [hsum_split]
            split_ifs with hpe
            · have hprod1 : (∏ i : { i : Fin k // i ≠ x },
                  if pe₁ i.1 = pe₂ i.1 then (1 : ℂ) else 0) = 1 :=
                Finset.prod_eq_one fun i _ => by simp [hpe i.1 i.2]
              rw [hprod1, mul_one]
            · have hex : ∃ i : { i : Fin k // i ≠ x }, pe₁ i.1 ≠ pe₂ i.1 := by
                by_contra hall
                push Not at hall
                exact hpe (fun i hi => hall ⟨i, hi⟩)
              rcases hex with ⟨i₀, hi₀⟩
              have hprod0 : (∏ i : { i : Fin k // i ≠ x },
                  if pe₁ i.1 = pe₂ i.1 then (1 : ℂ) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
              rw [hprod0, mul_zero, zero_mul]
  rw [hformula ch₁, hformula ch₂, hx]

end TargetProjector

/-! ### Strategies and optimal winning probability for `Ψ-QCG_k` (Definition 1 & Theorem 3) -/

/-- A strategy for the `k`-party quantum cloning game `Ψ-QCG_k` (`main.tex:260-267`, `290-295`):
a joint density matrix `ρ` on `R ⊗ ⨂_{i ∈ [k]} (P_i ⊗ E_i)` and, for each classical input
`x ∈ [k]` and party `i ∈ [k]`, a local CPTP channel `channel x i : (P_i ⊗ E_i) → P_i`. -/
structure PsiQCGStrategy (k : ℕ) (R P : Type*) (E J : Fin k → Type*)
    [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (E i)] where
  /-- The initial joint quantum state shared between the referee and all `k` parties. -/
  rho : Matrix (R × (∀ i : Fin k, P × E i)) (R × (∀ i : Fin k, P × E i)) ℂ
  /-- The initial state is a valid density matrix. -/
  isDensityMatrix_rho : IsDensityMatrix rho
  /-- Local CPTP channel applied by party `i` upon receiving classical input `x`. -/
  channel : Fin k → (i : Fin k) → KrausChannel (P × E i) P (J i)

/-- The winning probability `ω(Ψ-QCG_k, S)` of a strategy `S` (`main.tex:262-267`). -/
noncomputable def psiQCGWinProb {k : ℕ} {R P : Type*} {E J : Fin k → Type*}
    [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (E i)]
    (Ψ : EuclideanSpace ℂ (R × P)) (S : PsiQCGStrategy k R P E J) : ℝ :=
  (1 / (k : ℝ)) * ∑ x : Fin k,
    (psiPartyProj k x Ψ * (applyPartyChannels (S.channel x)).apply S.rho).trace.re

/-- The optimal winning probability `ω*(Ψ-QCG_k)` over all finite-dimensional auxiliary spaces
and Kraus CPTP strategies (`main.tex:269-272`). -/
noncomputable def psiQCGOptimalWinProb (k : ℕ) {R P : Type*}
    [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (Ψ : EuclideanSpace ℂ (R × P)) : ℝ :=
  sSup { p : ℝ | ∃ (dE dJ : Fin k → ℕ)
      (S : PsiQCGStrategy k R P (fun i => Fin (dE i)) (fun i => Fin (dJ i))),
      psiQCGWinProb Ψ S = p }

/-- **Upper bound of Theorem 3 (`\label{thm:bound_k_parties}`, `main.tex:291-295`)**:
for any `k > 0`, any target state `Ψ`, and ANY strategy `S` over arbitrary finite-dimensional
auxiliary Hilbert spaces `E i` and local CPTP channels,
`ω(Ψ-QCG_k, S) ≤ (1 / k) * ‖∑ x, |Ψ⟩⟨Ψ|_{R P_x} ⊗ I_{P_{≠ x}}‖`. -/
theorem psiQCG_winProb_le {k : ℕ} (hk : 0 < k) {R P : Type*} {E J : Fin k → Type*}
    [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (E i)]
    (Ψ : EuclideanSpace ℂ (R × P)) (S : PsiQCGStrategy k R P E J) :
    psiQCGWinProb Ψ S ≤ (1 / (k : ℝ)) * ‖psiQCGSumOp k Ψ‖ := by
  let diagCh : (i : Fin k) → KrausChannel (P × E i) P (J i) := fun i => S.channel i i
  let rhoTilde := (applyPartyChannels diagCh).apply S.rho
  have hrhoTilde : IsDensityMatrix rhoTilde :=
    (applyPartyChannels diagCh).apply_isDensityMatrix S.isDensityMatrix_rho
  have hcollapse : ∀ x : Fin k,
      (psiPartyProj k x Ψ * (applyPartyChannels (S.channel x)).apply S.rho).trace.re =
        (psiPartyProj k x Ψ * rhoTilde).trace.re := fun x =>
    congrArg Complex.re
      (trace_psiPartyProj_applyPartyChannels_congr x Ψ (S.channel x) diagCh rfl S.rho)
  rw [psiQCGWinProb]
  simp_rw [hcollapse]
  have hsum : (∑ x : Fin k, (psiPartyProj k x Ψ * rhoTilde).trace.re) =
      (psiQCGSumOp k Ψ * rhoTilde).trace.re := by
    rw [psiQCGSumOp, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [hsum]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact mul_le_mul_of_nonneg_left
    (re_trace_mul_le_l2_opNorm (psiQCGSumOp k Ψ) hrhoTilde) (by positivity)

/-- Build a pure-state, identity-channel strategy with trivial 1-dimensional ancillas `Fin 1`. -/
noncomputable def pureIdentityStrategy {k : ℕ} {R P : Type*}
    [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (φ : EuclideanSpace ℂ (R × (Fin k → P))) (hφ : ‖φ‖ = 1) :
    PsiQCGStrategy k R P (fun _ => Fin 1) (fun _ => Fin 1) where
  rho :=
    let e : (R × (∀ _ : Fin k, P × Fin 1)) ≃ (R × (Fin k → P)) :=
      { toFun := fun q => (q.1, fun i => (q.2 i).1)
        invFun := fun q => (q.1, fun i => (q.2 i, 0))
        left_inv := fun _ => Prod.ext rfl (funext fun _ => Prod.ext rfl (Subsingleton.elim _ _))
        right_inv := fun _ => rfl }
    Matrix.reindex e.symm e.symm (pureState φ)
  isDensityMatrix_rho := by
    let e : (R × (∀ _ : Fin k, P × Fin 1)) ≃ (R × (Fin k → P)) :=
      { toFun := fun q => (q.1, fun i => (q.2 i).1)
        invFun := fun q => (q.1, fun i => (q.2 i, 0))
        left_inv := fun _ => Prod.ext rfl (funext fun _ => Prod.ext rfl (Subsingleton.elim _ _))
        right_inv := fun _ => rfl }
    have hρ := isDensityMatrix_pureState hφ
    refine ⟨hρ.posSemidef.submatrix _, ?_⟩
    have htr : (Matrix.reindex e.symm e.symm (pureState φ)).trace = (pureState φ).trace :=
      Fintype.sum_equiv e (fun x => (pureState φ) (e x) (e x))
        (fun y => (pureState φ) y y) fun _ => rfl
    rw [htr, hρ.trace_eq_one]
  channel _ _ :=
    { kraus _ := Matrix.of fun p pe => if p = pe.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨p₁, e₁⟩ ⟨p₂, e₂⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
          Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        simp only [and_true]
        rw [Finset.sum_eq_single p₁]
        · simp
        · intro p _ hp; simp [hp]
        · simp }

theorem psiQCGWinProb_pureIdentityStrategy {k : ℕ} {R P : Type*}
    [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (Ψ : EuclideanSpace ℂ (R × P)) (φ : EuclideanSpace ℂ (R × (Fin k → P))) (hφ : ‖φ‖ = 1) :
    psiQCGWinProb Ψ (pureIdentityStrategy (k := k) φ hφ) =
      (1 / (k : ℝ)) * (psiQCGSumOp k Ψ * pureState φ).trace.re := by
  have happly : ∀ x : Fin k,
      (applyPartyChannels ((pureIdentityStrategy (k := k) φ hφ).channel x)).apply
        (pureIdentityStrategy (k := k) φ hφ).rho = pureState φ := by
    intro x
    rw [KrausChannel.apply_eq]
    ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
    simp only [applyPartyChannels, pureIdentityStrategy, Matrix.sum_apply,
      Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (fun _ => (0 : Fin 1))]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single (fun i => (p₂ i, (0 : Fin 1)))]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single (fun i => (p₁ i, (0 : Fin 1)))]
            · simp
            · intro pe₁ _ hne
              have hex : ∃ i : Fin k, p₁ i ≠ (pe₁ i).1 := by
                by_contra hall
                push Not at hall
                apply hne; funext i
                exact Prod.ext (hall i).symm (Subsingleton.elim _ _)
              rcases hex with ⟨i₀, hi₀⟩
              have hp0 : (∏ i : Fin k, if p₁ i = (pe₁ i).1 then (1 : ℂ) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
              simp [hp0]
            · simp
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · simp
        · intro pe₂ _ hne
          have hex : ∃ i : Fin k, p₂ i ≠ (pe₂ i).1 := by
            by_contra hall
            push Not at hall
            apply hne; funext i
            exact Prod.ext (hall i).symm (Subsingleton.elim _ _)
          rcases hex with ⟨i₀, hi₀⟩
          have hp0 : (∏ i : Fin k, if p₂ i = (pe₂ i).1 then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
          simp [hp0]
        · simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    · intro j _ hj; exfalso; exact hj (funext fun _ => Subsingleton.elim _ _)
    · simp
  rw [psiQCGWinProb]
  simp_rw [happly]
  rw [psiQCGSumOp, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- **Theorem 3 (`\label{thm:bound_k_parties}`, `main.tex:291-295`)**:
for every `k > 0` and every target state `Ψ` on finite nonempty spaces `R` and `P`,
`ω*(Ψ-QCG_k) = (1 / k) * ‖∑ x ∈ [k], |Ψ⟩⟨Ψ|_{R P_x} ⊗ I_{P_{≠ x}}‖`. -/
theorem psiQCG_optimalWinProb_eq {k : ℕ} (hk : 0 < k) {R P : Type*}
    [Fintype R] [Fintype P] [Nonempty R] [Nonempty P] [DecidableEq R] [DecidableEq P]
    (Ψ : EuclideanSpace ℂ (R × P)) :
    psiQCGOptimalWinProb k Ψ = (1 / (k : ℝ)) * ‖psiQCGSumOp k Ψ‖ := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
    exists_unit_re_trace_mul_pureState_eq_l2_opNorm (posSemidef_psiQCGSumOp k Ψ)
  let S₀ := pureIdentityStrategy (k := k) φ hφ_norm
  have hS₀ : psiQCGWinProb Ψ S₀ = (1 / (k : ℝ)) * ‖psiQCGSumOp k Ψ‖ := by
    rw [psiQCGWinProb_pureIdentityStrategy, hφ_eq]
  apply le_antisymm
  · refine csSup_le ⟨psiQCGWinProb Ψ S₀, ⟨fun _ => 1, fun _ => 1, S₀, rfl⟩⟩ ?_
    rintro p ⟨dE, dJ, S, rfl⟩
    exact psiQCG_winProb_le hk Ψ S
  · refine le_csSup ?_ ⟨fun _ => 1, fun _ => 1, S₀, hS₀⟩
    refine ⟨(1 / (k : ℝ)) * ‖psiQCGSumOp k Ψ‖, ?_⟩
    rintro p ⟨dE, dJ, S, rfl⟩
    exact psiQCG_winProb_le hk Ψ S

/-! ### The `k`-party EPR quantum cloning game `QCG_k` (Theorem 2, `main.tex:274-288`) -/

/-- Optimal winning probability `ω*(QCG_k)` of the `k`-party EPR quantum cloning game
(`main.tex:248-279`). -/
noncomputable def qcgOptimalWinProb (k : ℕ) : ℝ :=
  psiQCGOptimalWinProb k Cslib.Quantum.bell

/-- The explicit optimal state `|φ⟩ = √(2/(k(k+1))) ∑_{x ∈ [k]} |Φ⁺⟩_{R P_x} |0⟩_{P_{≠ x}}`
from `eq:optimal_strategy` (`main.tex:282`). -/
noncomputable def optimalCloningState (k : ℕ) : EuclideanSpace ℂ (Bool × (Fin k → Bool)) :=
  WithLp.toLp 2 fun q =>
    if q.1 = false then
      if q.2 = fun _ => false then
        ((k : ℝ) / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ)
      else 0
    else
      if ∃ x : Fin k, q.2 = Function.update (fun _ => false) x true then
        (1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ)
      else 0

theorem optimalCloningState_apply (k : ℕ) (q : Bool × (Fin k → Bool)) :
    (optimalCloningState k).ofLp q =
      if q.1 = false then
        if q.2 = fun _ => false then
          (((k : ℝ) / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
        else 0
      else
        if ∃ x : Fin k, q.2 = Function.update (fun _ => false) x true then
          ((1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
        else 0 := by
  rfl

theorem norm_optimalCloningState {k : ℕ} (hk : 0 < k) :
    ‖optimalCloningState k‖ = 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hprod_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hsq : ‖optimalCloningState k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∑ z : Fin k → Bool, ‖(optimalCloningState k).ofLp (false, z)‖ ^ 2 =
        (k : ℝ) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [optimalCloningState, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          div_pow, Real.sq_sqrt hprod_pos.le]
      · intro z _ hz; simp [optimalCloningState, hz]
      · simp
    have htrue : ∑ z : Fin k → Bool, ‖(optimalCloningState k).ofLp (true, z)‖ ^ 2 =
        (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      let S : Finset (Fin k → Bool) :=
        Finset.univ.image (fun x : Fin k => Function.update (fun _ => false) x true)
      have hcard : S.card = k := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro x y hxy
          have hx := congrFun hxy x
          simp only [Function.update_self] at hx
          by_contra hne
          rw [Function.update_of_ne hne] at hx
          exact Bool.noConfusion hx
      have hsum_eq : ∑ z : Fin k → Bool, ‖(optimalCloningState k).ofLp (true, z)‖ ^ 2 =
          ∑ z ∈ S, (1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun z hz => ?_
          rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
          have hex : ∃ y : Fin k, Function.update (fun _ => false) x true =
              Function.update (fun _ => false) y true := ⟨x, rfl⟩
          simp only [optimalCloningState, Bool.true_eq_false, ↓reduceIte, hex, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hprod_pos.le]
        · intro z _ hz
          have hnex : ¬∃ x : Fin k, z = Function.update (fun _ => false) x true := by
            rintro ⟨x, rfl⟩
            exact hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
          simp [optimalCloningState, hnex]
      rw [hsum_eq, Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    rw [hfalse, htrue]
    field_simp
    ring
  nlinarith [norm_nonneg (optimalCloningState k)]

/-- Quadratic-form formula for the EPR projector `psiPartyProj k x bell`. -/
private theorem re_inner_psiPartyProj_bell (k : ℕ) (x : Fin k)
    (ψ : EuclideanSpace ℂ (Bool × (Fin k → Bool))) :
    (inner ℂ ψ ((psiPartyProj k x Cslib.Quantum.bell).toEuclideanLin ψ)).re =
      (1 / 2 : ℝ) * ∑ z : { i : Fin k // i ≠ x } → Bool,
        ‖ψ.ofLp (false, fun i => if h : i = x then false else z ⟨i, h⟩) +
          ψ.ofLp (true, fun i => if h : i = x then true else z ⟨i, h⟩)‖ ^ 2 := by
  let extend (b : Bool) (z : { i : Fin k // i ≠ x } → Bool) : Fin k → Bool :=
    fun i => if h : i = x then b else z ⟨i, h⟩
  have hcomplex :
      inner ℂ ψ ((psiPartyProj k x Cslib.Quantum.bell).toEuclideanLin ψ) =
        ∑ z : { i : Fin k // i ≠ x } → Bool,
          ((1 / 2 : ℝ) : ℂ) *
            ((star (ψ.ofLp (false, extend false z)) + star (ψ.ofLp (true, extend true z))) *
              (ψ.ofLp (false, extend false z) + ψ.ofLp (true, extend true z))) := by
    rw [← trace_mul_pureState, psiPartyProj_eq_reindex]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, splitPartyEquiv, Equiv.coe_fn_mk,
      kroneckerMap_apply, Matrix.one_apply, pureState_apply]
    let e := splitPartyEquiv k x Bool Bool
    rw [Fintype.sum_equiv e _ (fun q₁ =>
      ∑ q₂ : (Bool × Bool) × ({ i : Fin k // i ≠ x } → Bool),
        pureState Cslib.Quantum.bell q₁.1 q₂.1 * (if q₁.2 = q₂.2 then 1 else 0) *
          (ψ.ofLp (e.symm q₂) * star (ψ.ofLp (e.symm q₁))))]
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hcollapse : ∀ a : Bool × Bool,
          (∑ q₂ : (Bool × Bool) × ({ i : Fin k // i ≠ x } → Bool),
            pureState Cslib.Quantum.bell a q₂.1 * (if z = q₂.2 then 1 else 0) *
              (ψ.ofLp (e.symm q₂) * star (ψ.ofLp (e.symm (a, z))))) =
          ∑ b : Bool × Bool,
            pureState Cslib.Quantum.bell a b *
              (ψ.ofLp (e.symm (b, z)) * star (ψ.ofLp (e.symm (a, z)))) := by
        intro a
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
        · simp
      simp_rw [hcollapse]
      have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          (1 / 2 : ℝ) := by
        rw [RCLike.star_def, Complex.conj_ofReal]
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have he0 : e.symm ((false, false), z) = (false, extend false z) := rfl
      have he1 : e.symm ((true, true), z) = (true, extend true z) := rfl
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, pureState_apply, bell_apply,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero,
        zero_add, star_zero, hsqrt, he0, he1]
      ring
    · intro q₁
      exact Fintype.sum_equiv e _ _ fun q₂ => by
        simp only [Equiv.symm_apply_apply, pureState_apply]
        rfl
  rw [hcomplex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hnorm : ((‖ψ.ofLp (false, extend false z) + ψ.ofLp (true, extend true z)‖ ^ 2 : ℝ) : ℂ) =
      (star (ψ.ofLp (false, extend false z)) + star (ψ.ofLp (true, extend true z))) *
        (ψ.ofLp (false, extend false z) + ψ.ofLp (true, extend true z)) := by
    rw [← star_add, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact operator norm evaluation `‖∑ x, |Φ⁺⟩⟨Φ⁺|_{R P_x} ⊗ I_{P_{≠ x}}‖ = (k + 1) / 2`
(`main.tex:472`). -/
theorem l2_opNorm_qcgSumOp_eq {k : ℕ} (hk : 0 < k) :
    ‖psiQCGSumOp k Cslib.Quantum.bell‖ = ((k : ℝ) + 1) / 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  apply le_antisymm
  · refine l2_opNorm_le_of_forall_re_inner_le (posSemidef_psiQCGSumOp k Cslib.Quantum.bell)
      (by positivity) fun ψ => ?_
    let zeros (z : Fin k → Bool) : ℕ := (Finset.univ.filter fun i : Fin k => z i = false).card
    let ones (z : Fin k → Bool) : ℕ := (Finset.univ.filter fun i : Fin k => z i = true).card
    have hzo : ∀ z : Fin k → Bool, zeros z + ones z = k := by
      intro z
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => z i = false)
          (Finset.univ.filter fun i : Fin k => z i = true) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
      have hunion : (Finset.univ.filter fun i : Fin k => z i = false) ∪
          (Finset.univ.filter fun i : Fin k => z i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases z i <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hterm_le : ∀ (x : Fin k) (z : { i : Fin k // i ≠ x } → Bool),
        let z0 : Fin k → Bool := fun i => if h : i = x then false else z ⟨i, h⟩
        let z1 : Fin k → Bool := fun i => if h : i = x then true else z ⟨i, h⟩
        (1 / 2 : ℝ) * ‖ψ.ofLp (false, z0) + ψ.ofLp (true, z1)‖ ^ 2 ≤
          (((k : ℝ) + 1) / (2 * (zeros z0 : ℝ))) * ‖ψ.ofLp (false, z0)‖ ^ 2 +
          (((k : ℝ) + 1) / (2 * (ones z1 : ℝ))) * ‖ψ.ofLp (true, z1)‖ ^ 2 := by
      intro x z z0 z1
      have hz0_pos : 0 < zeros z0 :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [z0]⟩⟩
      have hz1_pos : 0 < ones z1 :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [z1]⟩⟩
      have hsum_zo : zeros z0 + ones z1 = k + 1 := by
        have hones : ones z1 = ones z0 + 1 := by
          have hsub : (Finset.univ.filter fun i : Fin k => z1 i = true) =
              insert x (Finset.univ.filter fun i : Fin k => z0 i = true) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, z0, z1]
            by_cases h : i = x
            · subst h; simp
            · simp [h]
          have hnotmem : x ∉ (Finset.univ.filter fun i : Fin k => z0 i = true) := by
            simp [z0]
          change (Finset.univ.filter fun i : Fin k => z1 i = true).card =
            (Finset.univ.filter fun i : Fin k => z0 i = true).card + 1
          rw [hsub, Finset.card_insert_of_notMem hnotmem]
        have h := hzo z0
        omega
      let a : ℝ := zeros z0
      let b : ℝ := ones z1
      have ha : 0 < a := Nat.cast_pos.mpr hz0_pos
      have hb : 0 < b := Nat.cast_pos.mpr hz1_pos
      have hab : a + b = (k : ℝ) + 1 := by
        have hcast : ((zeros z0 + ones z1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
          congrArg Nat.cast hsum_zo
        simpa [a, b, Nat.cast_add] using hcast
      have htri : ‖ψ.ofLp (false, z0) + ψ.ofLp (true, z1)‖ ≤
          ‖ψ.ofLp (false, z0)‖ + ‖ψ.ofLp (true, z1)‖ := norm_add_le _ _
      have hsq1 : ‖ψ.ofLp (false, z0) + ψ.ofLp (true, z1)‖ ^ 2 ≤
          (‖ψ.ofLp (false, z0)‖ + ‖ψ.ofLp (true, z1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hamgm : 2 * ‖ψ.ofLp (false, z0)‖ * ‖ψ.ofLp (true, z1)‖ ≤
          (b / a) * ‖ψ.ofLp (false, z0)‖ ^ 2 + (a / b) * ‖ψ.ofLp (true, z1)‖ ^ 2 := by
        have hnonneg : 0 ≤ (Real.sqrt (b / a) * ‖ψ.ofLp (false, z0)‖ -
            Real.sqrt (a / b) * ‖ψ.ofLp (true, z1)‖) ^ 2 := sq_nonneg _
        have hmul : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have h1 : b / a * (a / b) = 1 := by field_simp
          rw [h1, Real.sqrt_one]
        have hsqa : Real.sqrt (b / a) ^ 2 = b / a := Real.sq_sqrt (by positivity)
        have hsqb : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (by positivity)
        nlinarith [hnonneg, hmul, hsqa, hsqb]
      have hkey : (1 / 2 : ℝ) * (‖ψ.ofLp (false, z0)‖ + ‖ψ.ofLp (true, z1)‖) ^ 2 ≤
          ((a + b) / (2 * a)) * ‖ψ.ofLp (false, z0)‖ ^ 2 +
          ((a + b) / (2 * b)) * ‖ψ.ofLp (true, z1)‖ ^ 2 := by
        have h1 : (a + b) / (2 * a) = (1 / 2) * (1 + b / a) := by field_simp
        have h2 : (a + b) / (2 * b) = (1 / 2) * (1 + a / b) := by field_simp; ring
        rw [h1, h2]
        nlinarith [hamgm]
      rw [← hab]
      exact (mul_le_mul_of_nonneg_left hsq1 (by norm_num)).trans hkey
    have hsum_expand :
        (inner ℂ ψ ((psiQCGSumOp k Cslib.Quantum.bell).toEuclideanLin ψ)).re =
          ∑ x : Fin k, (1 / 2 : ℝ) * ∑ z : { i : Fin k // i ≠ x } → Bool,
            ‖ψ.ofLp (false, fun i => if h : i = x then false else z ⟨i, h⟩) +
              ψ.ofLp (true, fun i => if h : i = x then true else z ⟨i, h⟩)‖ ^ 2 := by
      rw [psiQCGSumOp, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ => re_inner_psiPartyProj_bell k x ψ
    rw [hsum_expand]
    calc
      ∑ x : Fin k, (1 / 2 : ℝ) * ∑ z : { i : Fin k // i ≠ x } → Bool,
            ‖ψ.ofLp (false, fun i => if h : i = x then false else z ⟨i, h⟩) +
              ψ.ofLp (true, fun i => if h : i = x then true else z ⟨i, h⟩)‖ ^ 2
          ≤ ∑ x : Fin k, ∑ z : { i : Fin k // i ≠ x } → Bool,
              ((((k : ℝ) + 1) /
                  (2 * (zeros (fun i => if h : i = x then false else z ⟨i, h⟩) : ℝ))) *
                ‖ψ.ofLp (false, fun i => if h : i = x then false else z ⟨i, h⟩)‖ ^ 2 +
              (((k : ℝ) + 1) /
                  (2 * (ones (fun i => if h : i = x then true else z ⟨i, h⟩) : ℝ))) *
                ‖ψ.ofLp (true, fun i => if h : i = x then true else z ⟨i, h⟩)‖ ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun z _ => hterm_le x z
      _ = (∑ x : Fin k, ∑ z ∈ Finset.univ.filter (fun w : Fin k → Bool => w x = false),
            (((k : ℝ) + 1) / (2 * (zeros z : ℝ))) * ‖ψ.ofLp (false, z)‖ ^ 2) +
          (∑ x : Fin k, ∑ z ∈ Finset.univ.filter (fun w : Fin k → Bool => w x = true),
            (((k : ℝ) + 1) / (2 * (ones z : ℝ))) * ‖ψ.ofLp (true, z)‖ ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun x _ => ?_
              refine Finset.sum_nbij (fun z => fun i => if h : i = x then false else z ⟨i, h⟩)
                ?_ ?_ ?_ ?_
              · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
              · intro z₁ _ z₂ _ h
                funext ⟨i, hi⟩
                have := congrFun h i
                simpa [hi] using this
              · intro w hw
                have hwx : w x = false := (Finset.mem_filter.mp hw).2
                refine ⟨fun j => w j.1, Finset.mem_univ _, ?_⟩
                funext i; by_cases h : i = x
                · subst h; simp [hwx]
                · simp [h]
              · intro z _; rfl
            · refine Finset.sum_congr rfl fun x _ => ?_
              refine Finset.sum_nbij (fun z => fun i => if h : i = x then true else z ⟨i, h⟩)
                ?_ ?_ ?_ ?_
              · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
              · intro z₁ _ z₂ _ h
                funext ⟨i, hi⟩
                have := congrFun h i
                simpa [hi] using this
              · intro w hw
                have hwx : w x = true := (Finset.mem_filter.mp hw).2
                refine ⟨fun j => w j.1, Finset.mem_univ _, ?_⟩
                funext i; by_cases h : i = x
                · subst h; simp [hwx]
                · simp [h]
              · intro z _; rfl
      _ ≤ (∑ z : Fin k → Bool, (((k : ℝ) + 1) / 2) * ‖ψ.ofLp (false, z)‖ ^ 2) +
          (∑ z : Fin k → Bool, (((k : ℝ) + 1) / 2) * ‖ψ.ofLp (true, z)‖ ^ 2) := by
            have hswap0 :
                (∑ x : Fin k, ∑ z ∈ Finset.univ.filter (fun w : Fin k → Bool => w x = false),
                  (((k : ℝ) + 1) / (2 * (zeros z : ℝ))) * ‖ψ.ofLp (false, z)‖ ^ 2) =
                ∑ z : Fin k → Bool, (zeros z : ℝ) *
                  ((((k : ℝ) + 1) / (2 * (zeros z : ℝ))) * ‖ψ.ofLp (false, z)‖ ^ 2) := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hswap1 :
                (∑ x : Fin k, ∑ z ∈ Finset.univ.filter (fun w : Fin k → Bool => w x = true),
                  (((k : ℝ) + 1) / (2 * (ones z : ℝ))) * ‖ψ.ofLp (true, z)‖ ^ 2) =
                ∑ z : Fin k → Bool, (ones z : ℝ) *
                  ((((k : ℝ) + 1) / (2 * (ones z : ℝ))) * ‖ψ.ofLp (true, z)‖ ^ 2) := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hswap0, hswap1]
            refine add_le_add (Finset.sum_le_sum fun z _ => ?_) (Finset.sum_le_sum fun z _ => ?_)
            · by_cases hz : zeros z = 0
              · rw [hz]
                simp only [CharP.cast_eq_zero, mul_zero, div_zero, zero_mul]
                positivity
              · have hzp : (zeros z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
                have heq : (zeros z : ℝ) * ((((k : ℝ) + 1) / (2 * (zeros z : ℝ))) *
                    ‖ψ.ofLp (false, z)‖ ^ 2) = (((k : ℝ) + 1) / 2) * ‖ψ.ofLp (false, z)‖ ^ 2 := by
                  field_simp
                rw [heq]
            · by_cases hz : ones z = 0
              · rw [hz]
                simp only [CharP.cast_eq_zero, mul_zero, div_zero, zero_mul]
                positivity
              · have hzp : (ones z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
                have heq : (ones z : ℝ) * ((((k : ℝ) + 1) / (2 * (ones z : ℝ))) *
                    ‖ψ.ofLp (true, z)‖ ^ 2) = (((k : ℝ) + 1) / 2) * ‖ψ.ofLp (true, z)‖ ^ 2 := by
                  field_simp
                rw [heq]
      _ = (((k : ℝ) + 1) / 2) * ‖ψ‖ ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, EuclideanSpace.norm_sq_eq,
              Fintype.sum_prod_type, Fintype.sum_bool]
            ring
  · let φ := optimalCloningState k
    have hφ_norm : ‖φ‖ = 1 := norm_optimalCloningState hk
    have hprod_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
    have hval : (inner ℂ φ ((psiQCGSumOp k Cslib.Quantum.bell).toEuclideanLin φ)).re =
        ((k : ℝ) + 1) / 2 := by
      rw [psiQCGSumOp, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      have hterm : ∀ x : Fin k,
          (inner ℂ φ ((psiPartyProj k x Cslib.Quantum.bell).toEuclideanLin φ)).re =
            ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
        intro x
        rw [re_inner_psiPartyProj_bell, Finset.sum_eq_single (fun _ => false)]
        · have hz0 : (fun i : Fin k => if h : i = x then false else false) = fun _ => false := by
            funext i; split_ifs <;> rfl
          have hz1 : (fun i : Fin k => if h : i = x then true else false) =
              Function.update (fun _ => false) x true := by
            funext i; by_cases h : i = x
            · subst h; simp
            · simp [h]
          have hex : ∃ y : Fin k, Function.update (fun _ => false) x true =
              Function.update (fun _ => false) y true := ⟨x, rfl⟩
          simp only [φ, optimalCloningState, hz0, hz1, ↓reduceIte, Bool.true_eq_false, hex]
          have hadd : (((k : ℝ) / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) +
              ((1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) =
              ((((k : ℝ) + 1) / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hadd, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
            Real.sq_sqrt hprod_pos.le]
          field_simp
        · intro z _ hz
          have hne0 : (fun i : Fin k => if h : i = x then false else z ⟨i, h⟩) ≠
              fun _ => false := by
            intro h
            apply hz; funext ⟨i, hi⟩
            have hi' := congrFun h i
            simpa [hi] using hi'
          have hnex : ¬∃ y : Fin k,
              (fun i : Fin k => if h : i = x then true else z ⟨i, h⟩) =
                Function.update (fun _ => false) y true := by
            rintro ⟨y, hy⟩
            by_cases hyx : y = x
            · subst hyx
              apply hz; funext ⟨i, hi⟩
              have hi' := congrFun hy i
              simpa [hi] using hi'
            · have hx' := congrFun hy x
              simp [Ne.symm hyx] at hx'
          simp [φ, optimalCloningState, hne0, hnex]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hle := (Complex.re_le_norm _).trans (norm_inner_toEuclideanLin_le
      (psiQCGSumOp k Cslib.Quantum.bell) φ)
    rw [hval, hφ_norm, one_pow, mul_one] at hle
    exact hle

/-- **Theorem 2 (`\label{thm:w_k_parties_EPR}`, `main.tex:274-279`)**:
for every `k > 0`, the optimal winning probability of the `k`-party quantum cloning game is
`ω*(QCG_k) = 1 / 2 + 1 / (2 * k)`. -/
theorem qcg_optimalWinProb_eq {k : ℕ} (hk : 0 < k) :
    qcgOptimalWinProb k = 1 / 2 + 1 / (2 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [qcgOptimalWinProb, psiQCG_optimalWinProb_eq hk, l2_opNorm_qcgSumOp_eq hk]
  field_simp

/-- The explicit state `optimalCloningState k` (`\label{eq:optimal_strategy}`, `main.tex:282`)
with identity local channels attains the optimal winning probability `1 / 2 + 1 / (2 * k)`. -/
theorem qcg_winProb_optimalCloningState {k : ℕ} (hk : 0 < k) :
    psiQCGWinProb Cslib.Quantum.bell
      (pureIdentityStrategy (k := k) (optimalCloningState k) (norm_optimalCloningState hk)) =
      1 / 2 + 1 / (2 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [psiQCGWinProb_pureIdentityStrategy, trace_mul_pureState]
  have hle_top :
      (inner ℂ (optimalCloningState k)
        ((psiQCGSumOp k Cslib.Quantum.bell).toEuclideanLin (optimalCloningState k))).re =
      ((k : ℝ) + 1) / 2 := by
    have hprod_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
    rw [psiQCGSumOp, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    have hterm : ∀ x : Fin k,
        (inner ℂ (optimalCloningState k)
          ((psiPartyProj k x Cslib.Quantum.bell).toEuclideanLin (optimalCloningState k))).re =
          ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
      intro x
      rw [re_inner_psiPartyProj_bell, Finset.sum_eq_single (fun _ => false)]
      · have hz0 : (fun i : Fin k => if h : i = x then false else false) = fun _ => false := by
          funext i; split_ifs <;> rfl
        have hz1 : (fun i : Fin k => if h : i = x then true else false) =
            Function.update (fun _ => false) x true := by
          funext i; by_cases h : i = x
          · subst h; simp
          · simp [h]
        have hex : ∃ y : Fin k, Function.update (fun _ => false) x true =
            Function.update (fun _ => false) y true := ⟨x, rfl⟩
        simp only [optimalCloningState, hz0, hz1, ↓reduceIte, Bool.true_eq_false, hex]
        have hadd : (((k : ℝ) / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) +
            ((1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) =
            ((((k : ℝ) + 1) / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hadd, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hprod_pos.le]
        field_simp
      · intro z _ hz
        have hne0 : (fun i : Fin k => if h : i = x then false else z ⟨i, h⟩) ≠ fun _ => false := by
          intro h; apply hz; funext ⟨i, hi⟩; have := congrFun h i; simpa [hi] using this
        have hnex : ¬∃ y : Fin k,
            (fun i : Fin k => if h : i = x then true else z ⟨i, h⟩) =
              Function.update (fun _ => false) y true := by
          rintro ⟨y, hy⟩
          by_cases hyx : y = x
          · subst hyx; apply hz; funext ⟨i, hi⟩; have := congrFun hy i; simpa [hi] using this
          · have hx' := congrFun hy x; simp [Ne.symm hyx] at hx'
        simp [optimalCloningState, hne0, hnex]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hle_top]
  field_simp

/-- For `2` players, `ω*(QCG_2) = 3 / 4` (`main.tex:284`). -/
theorem qcg_optimalWinProb_two : qcgOptimalWinProb 2 = 3 / 4 := by
  rw [qcg_optimalWinProb_eq (by norm_num)]
  norm_num

/-- As the number of parties `k → ∞`, `ω*(QCG_k) → 1 / 2` (`main.tex:285-287`). -/
theorem tendsto_qcg_optimalWinProb :
    Filter.Tendsto qcgOptimalWinProb Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hev : (fun k : ℕ => 1 / 2 + 1 / (2 * (k : ℝ))) =ᶠ[Filter.atTop] qcgOptimalWinProb := by
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    exact (qcg_optimalWinProb_eq hk).symm
  refine Filter.Tendsto.congr' hev ?_
  have hzero : Filter.Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ)⁻¹) Filter.atTop
        (nhds ((1 / 2 : ℝ) * 0)) := h1.const_mul (1 / 2 : ℝ)
    simpa [one_div, mul_inv, mul_comm] using h2
  simpa using tendsto_const_nhds.add hzero

/-- The unentangled product state `|0⟩_R |0...0⟩` attains winning probability `1 / 2` for every
`k > 0` (`main.tex:288`). -/
theorem qcg_winProb_zeroProductState {k : ℕ} (hk : 0 < k) :
    let ψ₀ : EuclideanSpace ℂ (Bool × (Fin k → Bool)) := ket (false, fun _ => false)
    psiQCGWinProb Cslib.Quantum.bell
      (pureIdentityStrategy (k := k) ψ₀ (norm_ket _)) = 1 / 2 := by
  intro ψ₀
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [psiQCGWinProb_pureIdentityStrategy, trace_mul_pureState, psiQCGSumOp, map_sum,
    LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have hterm : ∀ x : Fin k,
      (inner ℂ ψ₀ ((psiPartyProj k x Cslib.Quantum.bell).toEuclideanLin ψ₀)).re = 1 / 2 := by
    intro x
    rw [re_inner_psiPartyProj_bell, Finset.sum_eq_single (fun _ => false)]
    · simp [ψ₀, ket_apply]
    · intro z _ hz
      have hne0 : (fun i : Fin k => if h : i = x then false else z ⟨i, h⟩) ≠ fun _ => false := by
        intro h; apply hz; funext ⟨i, hi⟩; have := congrFun h i; simpa [hi] using this
      simp [ψ₀, ket_apply, hne0]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Papers.arxiv_2410_22157
