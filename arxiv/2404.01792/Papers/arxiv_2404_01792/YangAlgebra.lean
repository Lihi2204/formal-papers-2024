module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.MetricAndLieAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Yang Algebra, Undeformed & Deformed $\mathfrak{so}(1,5; g)$ Brackets, and Born Dualities

Formalization of the algebraic core of Section 2 (lines 140–215) of Martinić-Bilać, Meljanac,
and Mignemi, "Realizations and star-product of doubly $\kappa$-deformed Yang models"
(`arXiv:2404.01792v1`), under standard Lean axioms.

## Main declarations

- `IsSo15gGenerators`, `complexGen_isSo15gGenerators`,
  `complexGenInSo15Deformed_isSo15gGenerators`, `congruentGen`, `IsSo15gGenerators.congruence`:
  $\mathfrak{so}(1,5; g)$ generator predicate, canonical matrix realizations, and congruence
  pushforward.
- `yangM`, `yangX`, `yangP`, `yangH`, undeformed Yang brackets (eqs. `eq:Yan`, `drY`, `coY`), and
  Born duality (`bornDualGen`, `bornDual_yang_brackets`).
- `sum_fin6_split`, `fin6_cases_castAdd`, `sum_mul_smul`: $4 \oplus 2$ index decomposition and
  block-summation helpers on `Fin 6`.
- All eight deformed Yang brackets (`deformed_yang*`, eqs. `newal`), genuine counterexamples to
  eqs. (192) and (204), and generalized Born duality (`bornDual_deformed_brackets`).

## Source correspondence and errata

- Matches Section 2 (lines 140–215) of `main.tex`
  (`arXiv:2404.01792v1`).
- Repaired source discrepancies with genuine counterexamples over $\mathbb{C}$:
  (1) eq. (192) omits factor $i$ on $[\tilde{P}_i, \tilde{P}_j]$;
  (2) eq. (204) writes $+\alpha b_i \tilde{H}$ instead of $-\alpha b_i \tilde{H}$.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Abstract $\mathfrak{so}(1,5; g)$ generators and congruence pushforward -/

section So15gGenerators

/-- Antisymmetric $6\mathrm{D}$ generators $M_{\mu\nu}$ satisfying $\mathfrak{so}(1,5; g)$
commutation relations with $M_{\mu\mu} = 0$. -/
structure IsSo15gGenerators {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (i : R) (g : Matrix (Fin 6) (Fin 6) R) (M : Fin 6 → Fin 6 → L) : Prop where
  antisymm : ∀ μ ν : Fin 6, M μ ν = -M ν μ
  diag_zero : ∀ μ : Fin 6, M μ μ = 0
  bracket : ∀ μ ν ρ σ : Fin 6,
    ⁅M μ ν, M ρ σ⁆ = i • (g μ ρ • M ν σ - g μ σ • M ν ρ - g ν ρ • M μ σ + g ν σ • M μ ρ)

/-- Construct `IsSo15gGenerators` when $2$-multiplication on `L` is injective. -/
theorem IsSo15gGenerators.of_two_smul_eq_zero {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {i : R} {g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → L}
    (hanti : ∀ μ ν : Fin 6, M μ ν = -M ν μ)
    (hbr : ∀ μ ν ρ σ : Fin 6,
      ⁅M μ ν, M ρ σ⁆ = i • (g μ ρ • M ν σ - g μ σ • M ν ρ - g ν ρ • M μ σ + g ν σ • M μ ρ))
    (h2 : ∀ x : L, (2 : R) • x = 0 → x = 0) : IsSo15gGenerators i g M :=
  ⟨hanti, fun μ => h2 _ (by rw [two_smul R (M μ μ)]; nth_rw 2 [hanti μ μ]; exact add_neg_cancel _),
    hbr⟩

/-- Construct `IsSo15gGenerators` from `antisymm` and `bracket` when `2` is invertible in `R`. -/
theorem IsSo15gGenerators.of_invertible_two {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Invertible (2 : R)] {i : R} {g : Matrix (Fin 6) (Fin 6) R}
    {M : Fin 6 → Fin 6 → L} (hanti : ∀ μ ν : Fin 6, M μ ν = -M ν μ)
    (hbr : ∀ μ ν ρ σ : Fin 6,
      ⁅M μ ν, M ρ σ⁆ = i • (g μ ρ • M ν σ - g μ σ • M ν ρ - g ν ρ • M μ σ + g ν σ • M μ ρ)) :
    IsSo15gGenerators i g M :=
  IsSo15gGenerators.of_two_smul_eq_zero hanti hbr fun _ hx => by
    simpa [smul_smul] using congrArg (fun y => (⅟(2 : R)) • y) hx

/-- Construct `IsSo15gGenerators` over a characteristic-zero field. -/
theorem IsSo15gGenerators.of_charZero_field {R L : Type*} [Field R] [CharZero R]
    [LieRing L] [LieAlgebra R L] {i : R} {g : Matrix (Fin 6) (Fin 6) R}
    {M : Fin 6 → Fin 6 → L} (hanti : ∀ μ ν : Fin 6, M μ ν = -M ν μ)
    (hbr : ∀ μ ν ρ σ : Fin 6,
      ⁅M μ ν, M ρ σ⁆ = i • (g μ ρ • M ν σ - g μ σ • M ν ρ - g ν ρ • M μ σ + g ν σ • M μ ρ)) :
    IsSo15gGenerators i g M :=
  IsSo15gGenerators.of_two_smul_eq_zero hanti hbr fun _ hx => by
    simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : R) ≠ 0)] using
      congrArg (fun y => (2 : R)⁻¹ • y) hx

/-- Canonical $6\mathrm{D}$ generator $M_{\mu\nu}^{(g)}$ viewed inside `so15Deformed g`. -/
@[expose]
def complexGenInSo15Deformed {R : Type*} [CommRing R] (i : R) {g : Matrix (Fin 6) (Fin 6) R}
    (hg : gᵀ = g) (μ ν : Fin 6) : so15Deformed g :=
  ⟨complexGen i g μ ν, complexGen_mem_skewAdjoint i hg μ ν⟩

theorem complexGenInSo15Deformed_def {R : Type*} [CommRing R] (i : R)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    complexGenInSo15Deformed i hg μ ν = ⟨complexGen i g μ ν, complexGen_mem_skewAdjoint i hg μ ν⟩ :=
  rfl

@[simp]
theorem coe_complexGenInSo15Deformed {R : Type*} [CommRing R] (i : R)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    (complexGenInSo15Deformed i hg μ ν : Matrix (Fin 6) (Fin 6) R) = complexGen i g μ ν := rfl

/-- Canonical matrix generators `complexGen i g` satisfy `IsSo15gGenerators i g`. -/
theorem complexGen_isSo15gGenerators {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) : IsSo15gGenerators i g (complexGen i g) :=
  ⟨complexGen_antisymm i g, complexGen_self i g, complexGen_bracket hi hg⟩

/-- Canonical subalgebra generators `complexGenInSo15Deformed i hg` satisfy
`IsSo15gGenerators i g` inside `so15Deformed g`. -/
theorem complexGenInSo15Deformed_isSo15gGenerators {R : Type*} [CommRing R] {i : R}
    (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) :
    IsSo15gGenerators i g (complexGenInSo15Deformed i hg) where
  antisymm μ ν := Subtype.ext (by simpa using complexGen_antisymm i g μ ν)
  diag_zero μ := Subtype.ext (by simpa using complexGen_self i g μ)
  bracket μ ν ρ σ := Subtype.ext (by simpa using complexGen_bracket hi hg μ ν ρ σ)

/-- Congruence pushforward $\tilde{M}_{\mu\nu} = \sum_{\gamma,\delta} S_{\mu\gamma}
S_{\nu\delta} M_{\gamma\delta}$. -/
@[expose]
def congruentGen {R L : Type*} [Ring R] [AddCommMonoid L] [Module R L]
    (S : Matrix (Fin 6) (Fin 6) R) (M : Fin 6 → Fin 6 → L) (μ ν : Fin 6) : L :=
  ∑ γ : Fin 6, ∑ δ : Fin 6, (S μ γ * S ν δ) • M γ δ

theorem congruentGen_def {R L : Type*} [Ring R] [AddCommMonoid L] [Module R L]
    (S : Matrix (Fin 6) (Fin 6) R) (M : Fin 6 → Fin 6 → L) (μ ν : Fin 6) :
    congruentGen S M μ ν = ∑ γ : Fin 6, ∑ δ : Fin 6, (S μ γ * S ν δ) • M γ δ := rfl

@[simp]
theorem congruentGen_one {R L : Type*} [Ring R] [AddCommMonoid L] [Module R L]
    (M : Fin 6 → Fin 6 → L) : congruentGen (1 : Matrix (Fin 6) (Fin 6) R) M = M := by
  ext μ ν; simp [congruentGen_def, Matrix.one_apply]

private theorem sum4_swap {ι L : Type*} [Fintype ι] [AddCommMonoid L] (F : ι → ι → ι → ι → L) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∀ a : ι, (∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ b, ∑ d, F a b c d := fun _ =>
    Finset.sum_comm
  have h2 : ∀ a c : ι, (∑ b, ∑ d, F a b c d) = ∑ d, ∑ b, F a b c d := fun _ _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [h2]
  exact Finset.sum_comm

theorem congruentGen_mul {R L : Type*} [CommRing R] [AddCommMonoid L] [Module R L]
    (S₁ S₂ : Matrix (Fin 6) (Fin 6) R) (M : Fin 6 → Fin 6 → L) :
    congruentGen (S₁ * S₂) M = congruentGen S₁ (congruentGen S₂ M) := by
  ext μ ν; simp only [congruentGen_def, Matrix.mul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [sum4_swap]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

private theorem finset_sum_lie {ι L : Type*} [LieRing L] (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ x ∈ s, f x, y⁆ = ∑ x ∈ s, ⁅f x, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, add_lie, ih]

private theorem finset_lie_sum {ι L : Type*} [LieRing L] (s : Finset ι) (x : L) (g : ι → L) :
    ⁅x, ∑ y ∈ s, g y⁆ = ∑ y ∈ s, ⁅x, g y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, lie_add, ih]

/-- Double sum of a skew-symmetric `Fin n × Fin n` family with zero diagonal vanishes. -/
theorem fin_sum_skew_zero {n : ℕ} {L : Type*} [AddCommGroup L]
    (A : Fin n → Fin n → L) (hanti : ∀ x y, A x y = -A y x) (hdiag : ∀ x, A x x = 0) :
    ∑ x : Fin n, ∑ y : Fin n, A x y = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, hdiag 0, zero_add]
    rw [Finset.sum_add_distrib, ih (fun i j => A i.succ j.succ) (fun _ _ => hanti _ _)
      (fun _ => hdiag _)]
    simp [hanti _ 0]

private theorem mul_eta_transpose_apply {R : Type*} [CommRing R]
    (S η : Matrix (Fin 6) (Fin 6) R) (μ ρ : Fin 6) :
    ∑ γ : Fin 6, ∑ α : Fin 6, S μ γ * η γ α * S ρ α = (S * η * Sᵀ) μ ρ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cong_bracket_term {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (u₁ u₂ v₁ v₂ : Fin 6 → R) (η : Matrix (Fin 6) (Fin 6) R) (M : Fin 6 → Fin 6 → L) (i : R) :
    (∑ γ : Fin 6, ∑ δ : Fin 6, ∑ α : Fin 6, ∑ β : Fin 6,
      (u₁ γ * u₂ δ * (v₁ α * v₂ β * (i * η γ α))) • M δ β) =
      (i * ∑ γ : Fin 6, ∑ α : Fin 6, u₁ γ * η γ α * v₁ α) •
        ∑ δ : Fin 6, ∑ β : Fin 6, (u₂ δ * v₂ β) • M δ β := by
  calc (∑ γ, ∑ δ, ∑ α, ∑ β, (u₁ γ * u₂ δ * (v₁ α * v₂ β * (i * η γ α))) • M δ β)
      = ∑ γ, ∑ α, (i * (u₁ γ * η γ α * v₁ α)) • ∑ δ, ∑ β, (u₂ δ * v₂ β) • M δ β := by
        refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_; simp only [Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring
    _ = _ := by simp only [← Finset.sum_smul, Finset.mul_sum]

/-- Congruence pushforward preserves `IsSo15gGenerators`: if `M` satisfies
`IsSo15gGenerators i η M` and `S * η * Sᵀ = g`, then `congruentGen S M` satisfies
`IsSo15gGenerators i g`. -/
theorem IsSo15gGenerators.congruence {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {η g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i η M) (S : Matrix (Fin 6) (Fin 6) R) (hg : S * η * Sᵀ = g) :
    IsSo15gGenerators i g (congruentGen S M) where
  antisymm μ ν := by
    apply eq_neg_of_add_eq_zero_left; simp only [congruentGen_def]
    nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun γ _ => ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun δ _ => by
      rw [mul_comm (S ν δ) (S μ γ), ← smul_add, hM.antisymm γ δ, neg_add_cancel, smul_zero]
  diag_zero μ := by
    simp only [congruentGen_def]
    exact fin_sum_skew_zero (fun γ δ => (S μ γ * S μ δ) • M γ δ)
      (fun γ δ => by rw [hM.antisymm γ δ, smul_neg, mul_comm (S μ γ) (S μ δ)])
      (fun γ => by rw [hM.diag_zero γ, smul_zero])
  bracket μ ν ρ σ := by
    rw [congruentGen_def, congruentGen_def]
    simp_rw [finset_sum_lie, smul_lie, finset_lie_sum, lie_smul, hM.bracket]
    simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ γ, ∑ δ, ∑ α, ∑ β, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η γ α))) • M δ β) =
        (i * g μ ρ) • congruentGen S M ν σ := by
      rw [cong_bracket_term (S μ) (S ν) (S ρ) (S σ) η M i, mul_eta_transpose_apply, hg,
        congruentGen_def]
    have h2 : (∑ γ, ∑ δ, ∑ α, ∑ β, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η γ β))) • M δ α) =
        (i * g μ σ) • congruentGen S M ν ρ := by
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun α β => (S μ _ * S ν _ * (S ρ α * S σ β * (i * η _ β))) • M _ α)]
      simp_rw [show ∀ γ δ β α : Fin 6, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η γ β))) • M δ α =
          (S μ γ * S ν δ * (S σ β * S ρ α * (i * η γ β))) • M δ α from fun _ _ _ _ => by
        congr 1; ring, cong_bracket_term (S μ) (S ν) (S σ) (S ρ) η M i, mul_eta_transpose_apply,
        hg, congruentGen_def]
    have h3 : (∑ γ, ∑ δ, ∑ α, ∑ β, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η δ α))) • M γ β) =
        (i * g ν ρ) • congruentGen S M μ σ := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ δ γ α β : Fin 6, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η δ α))) • M γ β =
          (S ν δ * S μ γ * (S ρ α * S σ β * (i * η δ α))) • M γ β from fun _ _ _ _ => by
        congr 1; ring, cong_bracket_term (S ν) (S μ) (S ρ) (S σ) η M i, mul_eta_transpose_apply,
        hg, congruentGen_def]
    have h4 : (∑ γ, ∑ δ, ∑ α, ∑ β, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η δ β))) • M γ α) =
        (i * g ν σ) • congruentGen S M μ ρ := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun α β => (S μ _ * S ν _ * (S ρ α * S σ β * (i * η _ β))) • M _ α)]
      simp_rw [show ∀ δ γ β α : Fin 6, (S μ γ * S ν δ * (S ρ α * S σ β * (i * η δ β))) • M γ α =
          (S ν δ * S μ γ * (S σ β * S ρ α * (i * η δ β))) • M γ α from fun _ _ _ _ => by
        congr 1; ring, cong_bracket_term (S ν) (S μ) (S σ) (S ρ) η M i, mul_eta_transpose_apply,
        hg, congruentGen_def]
    rw [h1, h2, h3, h4]

end So15gGenerators

/-! ### 2. $4 \oplus 2$ index decomposition and $6\mathrm{D}$ congruence helpers -/

section Fin6Helpers

theorem castAdd2_eq_iff (j k : Fin 4) : j.castAdd 2 = k.castAdd 2 ↔ j = k :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩

theorem castAdd_ne_four (j : Fin 4) : j.castAdd 2 ≠ 4 := by fin_cases j <;> decide

theorem castAdd_ne_five (j : Fin 4) : j.castAdd 2 ≠ 5 := by fin_cases j <;> decide

theorem eta6_castAdd_castAdd {R : Type*} [Ring R] (j k : Fin 4) :
    eta6 R (j.castAdd 2) (k.castAdd 2) = eta4 R j k := by fin_cases j <;> fin_cases k <;> simp

theorem sum_fin6_split {L : Type*} [AddCommMonoid L] (f : Fin 6 → L) :
    ∑ γ : Fin 6, f γ = (∑ k : Fin 4, f (k.castAdd 2)) + f 4 + f 5 := by
  rw [Fin.sum_univ_six, Fin.sum_univ_four]; rfl

theorem fin6_cases_castAdd {P : Fin 6 → Prop}
    (h4 : ∀ i : Fin 4, P (i.castAdd 2)) (p4 : P 4) (p5 : P 5) : ∀ μ : Fin 6, P μ
  | 0 => h4 0 | 1 => h4 1 | 2 => h4 2 | 3 => h4 3 | 4 => p4 | 5 => p5

theorem sum_mul_smul {R L : Type*} [CommRing R] [AddCommMonoid L] [Module R L]
    (c : R) (v : Fin 4 → R) (f : Fin 4 → L) :
    ∑ k : Fin 4, (c * v k) • f k = c • ∑ k : Fin 4, v k • f k := by
  simp_rw [← smul_smul, ← Finset.smul_sum]

theorem sum_mul_swap_smul {R L : Type*} [CommRing R] [AddCommMonoid L] [Module R L]
    (c d : R) (v : Fin 4 → R) (f : Fin 4 → L) :
    ∑ k : Fin 4, (c * (v k * d)) • f k = (c * d) • ∑ k : Fin 4, v k • f k := by
  simp_rw [show ∀ k, c * (v k * d) = (c * d) * v k from fun _ => by ring,
    ← smul_smul, ← Finset.smul_sum]

theorem sum2_mul_smul {R L : Type*} [CommRing R] [AddCommMonoid L] [Module R L]
    (c : R) (v : Fin 4 → Fin 4 → R) (f : Fin 4 → Fin 4 → L) :
    ∑ h : Fin 4, ∑ k : Fin 4, (c * v h k) • f h k =
      c • ∑ h : Fin 4, ∑ k : Fin 4, v h k • f h k := by
  simp_rw [← smul_smul, ← Finset.smul_sum]

end Fin6Helpers

/-! ### 3. Undeformed Yang generators, brackets (eqs. 148–152), and Born duality -/

section UndeformedYang

/-- Lorentz generators $\hat{M}_{ij}$ extracted from $6\mathrm{D}$ generators $M_{\mu\nu}$
($0 \le i, j \le 3$). -/
@[expose] def yangM {L : Type*} (M : Fin 6 → Fin 6 → L) (i j : Fin 4) : L :=
  M (i.castAdd 2) (j.castAdd 2)

/-- Yang position generators $\hat{x}_i = \beta \hat{M}_{i4}$ (eqs. 166, 219). -/
@[expose] def yangX {R L : Type*} [SMul R L] (β : R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) : L :=
  β • M (i.castAdd 2) 4

/-- Yang momentum generators $\hat{p}_i = \alpha \hat{M}_{i5}$ (eqs. 166, 219). -/
@[expose] def yangP {R L : Type*} [SMul R L] (α : R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) : L :=
  α • M (i.castAdd 2) 5

/-- Yang $x$-$p$ rotation generator $\hat{h} = \alpha \beta \hat{M}_{45}$ (eqs. 166, 219). -/
@[expose] def yangH {R L : Type*} [Mul R] [SMul R L] (α β : R) (M : Fin 6 → Fin 6 → L) : L :=
  (α * β) • M 4 5

theorem yangM_def {L : Type*} (M : Fin 6 → Fin 6 → L) (i j : Fin 4) :
    yangM M i j = M (i.castAdd 2) (j.castAdd 2) := rfl
theorem yangX_def {R L : Type*} [SMul R L] (β : R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    yangX β M i = β • M (i.castAdd 2) 4 := rfl
theorem yangP_def {R L : Type*} [SMul R L] (α : R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    yangP α M i = α • M (i.castAdd 2) 5 := rfl
theorem yangH_def {R L : Type*} [Mul R] [SMul R L] (α β : R) (M : Fin 6 → Fin 6 → L) :
    yangH α β M = (α * β) • M 4 5 := rfl

theorem yangM_antisymm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {i : R}
    {g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i g M)
    (j k : Fin 4) : yangM M j k = -yangM M k j := hM.antisymm (j.castAdd 2) (k.castAdd 2)

theorem yangM_self {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {i : R}
    {g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i g M)
    (j : Fin 4) : yangM M j j = 0 := hM.diag_zero (j.castAdd 2)

theorem congruentGen_topLeft_castAdd {R L : Type*} [CommRing R] [AddCommMonoid L]
    [Module R L] (S : Matrix (Fin 6) (Fin 6) R)
    (hS : ∀ i : Fin 4, ∀ γ : Fin 6, S (i.castAdd 2) γ = if γ = i.castAdd 2 then 1 else 0)
    (M : Fin 6 → Fin 6 → L) (i j : Fin 4) :
    yangM (congruentGen S M) i j = yangM M i j := by
  simp [yangM_def, congruentGen_def, hS i, hS j]

theorem congruentGen_topLeft_col {R L : Type*} [CommRing R] [AddCommMonoid L]
    [Module R L] (S : Matrix (Fin 6) (Fin 6) R)
    (hS : ∀ i : Fin 4, ∀ γ : Fin 6, S (i.castAdd 2) γ = if γ = i.castAdd 2 then 1 else 0)
    (M : Fin 6 → Fin 6 → L) (i : Fin 4) (c : Fin 6) :
    congruentGen S M (i.castAdd 2) c =
      (∑ k : Fin 4, S c (k.castAdd 2) • yangM M i k) +
        S c 4 • M (i.castAdd 2) 4 + S c 5 • M (i.castAdd 2) 5 := by
  have hinner : ∀ γ : Fin 6, (∑ δ : Fin 6, (S (i.castAdd 2) γ * S c δ) • M γ δ) =
      if γ = i.castAdd 2 then ∑ δ : Fin 6, S c δ • M γ δ else 0 := fun γ => by
    rw [hS i]; split_ifs <;> simp
  simp only [congruentGen_def, hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sum_fin6_split, yangM_def]

theorem sum_raise4_antisymm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {g : Matrix (Fin 6) (Fin 6) R} (M : Fin 6 → Fin 6 → L) (hM : IsSo15gGenerators i g M)
    (a b : Fin 4 → R) :
    ∑ h : Fin 4, ∑ k : Fin 4, (raise4 b h * raise4 a k) • yangM M h k =
      -∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM M h k := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [yangM_antisymm hM _ _, smul_neg, mul_comm]

theorem sum_raise4_skew_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {g : Matrix (Fin 6) (Fin 6) R} (M : Fin 6 → Fin 6 → L) (hM : IsSo15gGenerators i g M)
    (a : Fin 4 → R) : ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 a k) • yangM M h k = 0 :=
  fin_sum_skew_zero _ (fun h k => by rw [yangM_antisymm hM h k, smul_neg, mul_comm])
    (fun h => by rw [yangM_self hM h, smul_zero])

section UndeformedBrackets

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {i : R} {M : Fin 6 → Fin 6 → L}

/-- Lorentz subalgebra commutation relation $[\hat{M}_{jk}, \hat{M}_{lm}]$. -/
theorem yangM_yangM_bracket (hM : IsSo15gGenerators i (eta6 R) M) (j k l m : Fin 4) :
    ⁅yangM M j k, yangM M l m⁆ = i • (eta4 R j l • yangM M k m - eta4 R j m • yangM M k l -
      eta4 R k l • yangM M j m + eta4 R k m • yangM M j l) := by
  simp only [yangM_def, hM.bracket, eta6_castAdd_castAdd]

/-- Undeformed Yang bracket $[\hat{x}_j, \hat{x}_k] = i \beta^2 \hat{M}_{jk}$ (eq. 148). -/
theorem yangX_yangX_bracket (hM : IsSo15gGenerators i (eta6 R) M) (β : R) (j k : Fin 4) :
    ⁅yangX β M j, yangX β M k⁆ = (i * β ^ 2) • yangM M j k := by
  simp only [yangX_def, yangM_def, smul_lie, lie_smul, hM.bracket, hM.diag_zero 4]
  simp [castAdd_ne_four j, (castAdd_ne_four k).symm]; module

/-- Undeformed Yang bracket $[\hat{p}_j, \hat{p}_k] = i \alpha^2 \hat{M}_{jk}$ (eq. 148). -/
theorem yangP_yangP_bracket (hM : IsSo15gGenerators i (eta6 R) M) (α : R) (j k : Fin 4) :
    ⁅yangP α M j, yangP α M k⁆ = (i * α ^ 2) • yangM M j k := by
  simp only [yangP_def, yangM_def, smul_lie, lie_smul, hM.bracket, hM.diag_zero 5]
  simp [castAdd_ne_five j, (castAdd_ne_five k).symm]; module

/-- Undeformed Yang bracket $[\hat{x}_j, \hat{p}_k] = i \eta_{jk} \hat{h}$ (eq. 148). -/
theorem yangX_yangP_bracket (hM : IsSo15gGenerators i (eta6 R) M) (α β : R) (j k : Fin 4) :
    ⁅yangX β M j, yangP α M k⁆ = (i * eta4 R j k) • yangH α β M := by
  simp only [yangX_def, yangP_def, yangH_def, smul_lie, lie_smul, hM.bracket, eta6_castAdd_castAdd]
  simp [castAdd_ne_five j, (castAdd_ne_four k).symm, -eta4_apply]; module

/-- Undeformed Yang bracket $[\hat{h}, \hat{x}_j] = i \beta^2 \hat{p}_j$ (eq. 151). -/
theorem yangH_yangX_bracket (hM : IsSo15gGenerators i (eta6 R) M) (α β : R) (j : Fin 4) :
    ⁅yangH α β M, yangX β M j⁆ = (i * β ^ 2) • yangP α M j := by
  simp only [yangH_def, yangX_def, yangP_def, smul_lie, lie_smul, hM.bracket]
  rw [hM.antisymm 5 (j.castAdd 2)]
  simp [(castAdd_ne_four j).symm, (castAdd_ne_five j).symm]; module

/-- Undeformed Yang bracket $[\hat{h}, \hat{p}_j] = -i \alpha^2 \hat{x}_j$ (eq. 151). -/
theorem yangH_yangP_bracket (hM : IsSo15gGenerators i (eta6 R) M) (α β : R) (j : Fin 4) :
    ⁅yangH α β M, yangP α M j⁆ = -(i * α ^ 2) • yangX β M j := by
  simp only [yangH_def, yangP_def, yangX_def, smul_lie, lie_smul, hM.bracket]
  rw [hM.antisymm 4 (j.castAdd 2)]
  simp [(castAdd_ne_four j).symm, (castAdd_ne_five j).symm]; module

/-- Lorentz vector action $[\hat{M}_{jk}, \hat{x}_l] = i(\eta_{jl} \hat{x}_k -
\eta_{kl} \hat{x}_j)$. -/
theorem yangM_yangX_bracket (hM : IsSo15gGenerators i (eta6 R) M) (β : R) (j k l : Fin 4) :
    ⁅yangM M j k, yangX β M l⁆ = i • (eta4 R j l • yangX β M k - eta4 R k l • yangX β M j) := by
  simp only [yangM_def, yangX_def, lie_smul, hM.bracket, eta6_castAdd_castAdd]
  simp [castAdd_ne_four j, castAdd_ne_four k, -eta4_apply]; module

/-- Lorentz vector action $[\hat{M}_{jk}, \hat{p}_l] = i(\eta_{jl} \hat{p}_k -
\eta_{kl} \hat{p}_j)$. -/
theorem yangM_yangP_bracket (hM : IsSo15gGenerators i (eta6 R) M) (α : R) (j k l : Fin 4) :
    ⁅yangM M j k, yangP α M l⁆ = i • (eta4 R j l • yangP α M k - eta4 R k l • yangP α M j) := by
  simp only [yangM_def, yangP_def, lie_smul, hM.bracket, eta6_castAdd_castAdd]
  simp [castAdd_ne_five j, castAdd_ne_five k, -eta4_apply]; module

/-- Lorentz scalar property $[\hat{M}_{jk}, \hat{h}] = 0$. -/
theorem yangM_yangH_bracket (hM : IsSo15gGenerators i (eta6 R) M) (α β : R) (j k : Fin 4) :
    ⁅yangM M j k, yangH α β M⁆ = 0 := by
  simp only [yangM_def, yangH_def, lie_smul, hM.bracket]
  simp [castAdd_ne_four j, castAdd_ne_four k, castAdd_ne_five j, castAdd_ne_five k]

end UndeformedBrackets

/-- Born-duality transformation on $6\mathrm{D}$ generators:
$M'_{i4} = -M_{i5}$, $M'_{i5} = M_{i4}$, $M'_{ij} = M_{ij}$, $M'_{45} = -M_{54}$
(lines 162–163, 213–214). -/
@[expose]
def bornDualGen {L : Type*} [AddCommGroup L] (M : Fin 6 → Fin 6 → L) (μ ν : Fin 6) : L :=
  let f : Fin 6 → Fin 6 := fun x => if x = 4 then 5 else if x = 5 then 4 else x
  let s : Fin 6 → ℤ := fun x => if x = 4 then -1 else 1
  (s μ * s ν) • M (f μ) (f ν)

theorem bornDualGen_def {L : Type*} [AddCommGroup L] (M : Fin 6 → Fin 6 → L) (μ ν : Fin 6) :
    bornDualGen M μ ν = ((if μ = 4 then (-1 : ℤ) else 1) * (if ν = 4 then (-1 : ℤ) else 1)) •
      M (if μ = 4 then 5 else if μ = 5 then 4 else μ)
        (if ν = 4 then 5 else if ν = 5 then 4 else ν) := rfl

private def bornDualMat (R : Type*) [Ring R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun μ ν =>
    if μ = 4 then if ν = 5 then -1 else 0
    else if μ = 5 then if ν = 4 then 1 else 0 else if μ = ν then 1 else 0

private theorem bornDualGen_eq_congruentGen {R L : Type*} [Ring R] [AddCommGroup L]
    [Module R L] (M : Fin 6 → Fin 6 → L) : bornDualGen M = congruentGen (bornDualMat R) M := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [bornDualGen_def, congruentGen_def, bornDualMat]

private theorem bornDualMat_mul_eta6_mul_transpose (R : Type*) [CommRing R] :
    bornDualMat R * eta6 R * (bornDualMat R)ᵀ = eta6 R := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, bornDualMat]

theorem yangM_bornDualGen {L : Type*} [AddCommGroup L] (M : Fin 6 → Fin 6 → L) (j k : Fin 4) :
    yangM (bornDualGen M) j k = yangM M j k := by
  simp [yangM_def, bornDualGen_def, castAdd_ne_four, castAdd_ne_five]

theorem yangX_bornDualGen {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (α : R) (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangX α (bornDualGen M) j = -yangP α M j := by
  simp [yangX_def, yangP_def, bornDualGen_def, castAdd_ne_four, castAdd_ne_five, smul_neg]

theorem yangP_bornDualGen {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (β : R) (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangP β (bornDualGen M) j = yangX β M j := by
  simp [yangP_def, yangX_def, bornDualGen_def, castAdd_ne_four, castAdd_ne_five]

theorem yangH_bornDualGen {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {i : R}
    {g : Matrix (Fin 6) (Fin 6) R} (α β : R) {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i g M) : yangH β α (bornDualGen M) = yangH α β M := by
  simp only [yangH_def, bornDualGen_def]; norm_num
  rw [hM.antisymm 5 4, smul_neg, neg_neg, mul_comm β α]

/-- Born duality preserves `IsSo15gGenerators i (eta6 R)` (lines 162–163). -/
theorem bornDualGen_isSo15gGenerators_eta6 {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i (eta6 R) M) :
    IsSo15gGenerators i (eta6 R) (bornDualGen M) := by
  rw [bornDualGen_eq_congruentGen (R := R)]
  exact hM.congruence (bornDualMat R) (bornDualMat_mul_eta6_mul_transpose R)

/-- Undeformed Yang algebra invariance under Born duality ($\alpha \leftrightarrow \beta$,
$\hat{x}_i \mapsto -\hat{p}_i$, $\hat{p}_i \mapsto \hat{x}_i$, $\hat{M}_{ij} \mapsto \hat{M}_{ij}$,
$\hat{h} \mapsto \hat{h}$). -/
theorem bornDual_yang_brackets {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} (α β : R) {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i (eta6 R) M) :
    (∀ j k : Fin 4, ⁅-yangP α M j, -yangP α M k⁆ = (i * α ^ 2) • yangM M j k) ∧
    (∀ j k : Fin 4, ⁅yangX β M j, yangX β M k⁆ = (i * β ^ 2) • yangM M j k) ∧
    (∀ j k : Fin 4, ⁅-yangP α M j, yangX β M k⁆ = (i * eta4 R j k) • yangH α β M) ∧
    (∀ j : Fin 4, ⁅yangH α β M, -yangP α M j⁆ = (i * α ^ 2) • yangX β M j) ∧
    (∀ j : Fin 4, ⁅yangH α β M, yangX β M j⁆ = (i * β ^ 2) • yangP α M j) := by
  have hB := bornDualGen_isSo15gGenerators_eta6 hM
  refine ⟨fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j => ?_, fun j => ?_⟩
  · simpa [yangX_bornDualGen, yangM_bornDualGen] using yangX_yangX_bracket hB α j k
  · simpa [yangP_bornDualGen, yangM_bornDualGen] using yangP_yangP_bracket hB β j k
  · simpa [yangX_bornDualGen, yangP_bornDualGen, yangH_bornDualGen α β hM] using
      yangX_yangP_bracket hB β α j k
  · simpa [yangH_bornDualGen α β hM, yangX_bornDualGen, yangP_bornDualGen] using
      yangH_yangX_bracket hB β α j
  · simpa [yangH_bornDualGen α β hM, yangP_bornDualGen, yangX_bornDualGen] using
      yangH_yangP_bracket hB β α j

end UndeformedYang

/-! ### 4. Deformed Yang algebra brackets (eqs. 190–205), errata, and Born duality -/

section DeformedBrackets

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {i A B r : R} {a b : Fin 4 → R} {M : Fin 6 → Fin 6 → L}

/-- Undeformed Lorentz subalgebra bracket $[\tilde{M}_{jk}, \tilde{M}_{lm}]$. -/
theorem deformed_yangM_yangM_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (j k l m : Fin 4) :
    ⁅yangM M j k, yangM M l m⁆ =
      i • (eta4 R j l • yangM M k m - eta4 R j m • yangM M k l -
        eta4 R k l • yangM M j m + eta4 R k m • yangM M j l) := by
  simp only [yangM_def, hM.bracket, deformedMetric_apply_castAdd]

/-- Deformed Yang bracket $[\tilde{X}_j, \tilde{X}_k] = i(\beta^2 \tilde{A} \tilde{M}_{jk} +
\beta(a_j \tilde{X}_k - a_k \tilde{X}_j))$ (eq. 190). -/
theorem deformed_yangX_yangX_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (β : R) (j k : Fin 4) :
    ⁅yangX β M j, yangX β M k⁆ =
      i • ((β ^ 2 * aTilde A a) • yangM M j k + β • (a j • yangX β M k - a k • yangX β M j)) := by
  simp only [yangX_def, yangM_def, smul_lie, lie_smul, hM.bracket, hM.diag_zero 4,
    deformedMetric_apply_castAdd_four, deformedMetric_apply_four_castAdd,
    deformedMetric_apply_four_four]
  rw [hM.antisymm 4 (k.castAdd 2)]; module

/-- Deformed Yang bracket $[\tilde{P}_j, \tilde{P}_k] = i(\alpha^2 \tilde{B} \tilde{M}_{jk} +
\alpha(b_j \tilde{P}_k - b_k \tilde{P}_j))$ (repaired eq. 192 restoring the missing $i$). -/
theorem deformed_yangP_yangP_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (α : R) (j k : Fin 4) :
    ⁅yangP α M j, yangP α M k⁆ =
      i • ((α ^ 2 * bTilde B b) • yangM M j k + α • (b j • yangP α M k - b k • yangP α M j)) := by
  simp only [yangP_def, yangM_def, smul_lie, lie_smul, hM.bracket, hM.diag_zero 5,
    deformedMetric_apply_castAdd_five, deformedMetric_apply_five_castAdd,
    deformedMetric_apply_five_five]
  rw [hM.antisymm 5 (k.castAdd 2)]; module

/-- Deformed Yang bracket $[\tilde{X}_j, \tilde{P}_k] = i(\eta_{jk} \tilde{H} +
\alpha b_j \tilde{X}_k - \beta a_k \tilde{P}_j + \alpha\beta \tilde{\rho} \tilde{M}_{jk})$
(eq. 194). -/
theorem deformed_yangX_yangP_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (α β : R) (j k : Fin 4) :
    ⁅yangX β M j, yangP α M k⁆ =
      i • (eta4 R j k • yangH α β M + (α * b j) • yangX β M k - (β * a k) • yangP α M j +
        (α * β * rhoTilde A B r a b) • yangM M j k) := by
  simp only [yangX_def, yangP_def, yangH_def, yangM_def, smul_lie, lie_smul, hM.bracket,
    deformedMetric_apply_castAdd, deformedMetric_apply_castAdd_five,
    deformedMetric_apply_four_castAdd, deformedMetric_apply_four_five]
  rw [hM.antisymm 4 (k.castAdd 2)]; module

/-- Deformed Lorentz-position bracket $[\tilde{M}_{jk}, \tilde{X}_l]$ (eq. 196). -/
theorem deformed_yangM_yangX_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (β : R) (j k l : Fin 4) :
    ⁅yangM M j k, yangX β M l⁆ =
      i • (eta4 R j l • yangX β M k - eta4 R k l • yangX β M j +
        β • (a j • yangM M l k - a k • yangM M l j)) := by
  simp only [yangM_def, yangX_def, lie_smul, hM.bracket, deformedMetric_apply_castAdd,
    deformedMetric_apply_castAdd_four]
  rw [hM.antisymm (k.castAdd 2) (l.castAdd 2), hM.antisymm (j.castAdd 2) (l.castAdd 2)]; module

/-- Deformed Lorentz-momentum bracket $[\tilde{M}_{jk}, \tilde{P}_l]$ (eq. 198). -/
theorem deformed_yangM_yangP_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (α : R) (j k l : Fin 4) :
    ⁅yangM M j k, yangP α M l⁆ =
      i • (eta4 R j l • yangP α M k - eta4 R k l • yangP α M j +
        α • (b j • yangM M l k - b k • yangM M l j)) := by
  simp only [yangM_def, yangP_def, lie_smul, hM.bracket, deformedMetric_apply_castAdd,
    deformedMetric_apply_castAdd_five]
  rw [hM.antisymm (k.castAdd 2) (l.castAdd 2), hM.antisymm (j.castAdd 2) (l.castAdd 2)]; module

/-- Deformed Lorentz-$H$ bracket $[\tilde{M}_{jk}, \tilde{H}]$ (eq. 200). -/
theorem deformed_yangM_yangH_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (α β : R) (j k : Fin 4) :
    ⁅yangM M j k, yangH α β M⁆ =
      i • (α • (b k • yangX β M j - b j • yangX β M k) -
        β • (a k • yangP α M j - a j • yangP α M k)) := by
  simp only [yangM_def, yangH_def, yangX_def, yangP_def, lie_smul, hM.bracket,
    deformedMetric_apply_castAdd_four, deformedMetric_apply_castAdd_five]; module

/-- Deformed bracket $[\tilde{H}, \tilde{X}_j] =
i(\beta^2 \tilde{A} \tilde{P}_j - \alpha\beta \tilde{\rho} \tilde{X}_j - \beta a_j \tilde{H})$
(eq. 202). -/
theorem deformed_yangH_yangX_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (α β : R) (j : Fin 4) :
    ⁅yangH α β M, yangX β M j⁆ =
      i • ((β ^ 2 * aTilde A a) • yangP α M j -
        (α * β * rhoTilde A B r a b) • yangX β M j - (β * a j) • yangH α β M) := by
  simp only [yangH_def, yangX_def, yangP_def, smul_lie, lie_smul, hM.bracket, hM.diag_zero 4,
    deformedMetric_apply_four_castAdd, deformedMetric_apply_four_four,
    deformedMetric_apply_five_castAdd, deformedMetric_apply_five_four]
  rw [hM.antisymm 5 4, hM.antisymm 5 (j.castAdd 2), hM.antisymm 4 (j.castAdd 2)]; module

/-- Deformed bracket $[\tilde{H}, \tilde{P}_j] =
i(-\alpha^2 \tilde{B} \tilde{X}_j + \alpha\beta \tilde{\rho} \tilde{P}_j - \alpha b_j \tilde{H})$
(repaired eq. 204, correcting $+\alpha b_j \tilde{H}$ to $-\alpha b_j \tilde{H}$). -/
theorem deformed_yangH_yangP_bracket (hM : IsSo15gGenerators i (deformedMetric A B r a b) M)
    (α β : R) (j : Fin 4) :
    ⁅yangH α β M, yangP α M j⁆ =
      i • (-(α ^ 2 * bTilde B b) • yangX β M j +
        (α * β * rhoTilde A B r a b) • yangP α M j - (α * b j) • yangH α β M) := by
  simp only [yangH_def, yangP_def, yangX_def, smul_lie, lie_smul, hM.bracket, hM.diag_zero 5,
    deformedMetric_apply_four_castAdd, deformedMetric_apply_four_five,
    deformedMetric_apply_five_castAdd, deformedMetric_apply_five_five]
  rw [hM.antisymm 5 (j.castAdd 2), hM.antisymm 4 (j.castAdd 2)]; module

end DeformedBrackets

section DeformedErrataAndBornDuality

/-- Genuine-carrier counterexample over $\mathbb{C}$ to the missing factor $i$ in eq. (192) of
`arXiv:2404.01792v1`. -/
theorem deformed_yangP_yangP_paper_counterexample :
    let g := deformedMetric (1 : ℂ) 1 0 0 0
    let M := complexGen Complex.I g
    IsSo15gGenerators Complex.I g M ∧
      ⁅yangP 1 M 0, yangP 1 M 1⁆ ≠
        ((1 : ℂ) ^ 2 * bTilde 1 0) • yangM M 0 1 +
          (1 : ℂ) • ((0 : Fin 4 → ℂ) 0 • yangP 1 M 1 - (0 : Fin 4 → ℂ) 1 • yangP 1 M 0) := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (deformedMetric_transpose (1 : ℂ) 1 0 0 0)
  have hm51 : deformedMetric (1 : ℂ) 1 0 0 0 5 1 = 0 := by
    simpa using deformedMetric_apply_five_castAdd (1 : ℂ) 1 0 0 0 1
  have hm11 : deformedMetric (1 : ℂ) 1 0 0 0 1 1 = 1 := by
    simpa using deformedMetric_apply_castAdd (1 : ℂ) 1 0 0 0 1 1
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.re (congrFun (congrFun h 0) 1)
  simp [Ring.lie_def, yangP_def, yangM_def, bTilde_def, lorentzSq_def, lorentzDot_def,
    Matrix.mul_apply, hm51, hm11] at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ to the wrong sign $+\alpha b_i \tilde{H}$ in
eq. (204) of `arXiv:2404.01792v1`. -/
theorem deformed_yangH_yangP_paper_counterexample :
    let b : Fin 4 → ℂ := ![1, 0, 0, 0]
    let g := deformedMetric (1 : ℂ) 1 0 0 b
    let M := complexGen Complex.I g
    IsSo15gGenerators Complex.I g M ∧
      ⁅yangH 1 1 M, yangP 1 M 0⁆ ≠
        Complex.I • (-(1 ^ 2 * bTilde 1 b) • yangX 1 M 0 +
          (1 * 1 * rhoTilde 1 1 0 0 b) • yangP 1 M 0 + (1 * b 0) • yangH 1 1 M) := by
  let b : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (deformedMetric_transpose (1 : ℂ) 1 0 0 b)
  have hm50 : deformedMetric (1 : ℂ) 1 0 0 ![1, 0, 0, 0] 5 0 = 1 := by
    simpa using deformedMetric_apply_five_castAdd (1 : ℂ) 1 0 0 ![1, 0, 0, 0] 0
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.re (congrFun (congrFun h 4) 0)
  simp [Ring.lie_def, yangH_def, yangP_def, yangX_def, bTilde_def, rhoTilde_def, lorentzSq_def,
    lorentzDot_def, Matrix.mul_apply, Fin.sum_univ_six, hm50] at he; norm_num at he

theorem aTilde_bornDual {R : Type*} [CommRing R] (B : R) (b : Fin 4 → R) :
    aTilde B (-b) = bTilde B b := by
  simp only [aTilde_def, bTilde_def, lorentzSq_def, lorentzDot_def, Pi.neg_apply]; ring

theorem bTilde_bornDual {R : Type*} [CommRing R] (A : R) (a : Fin 4 → R) :
    bTilde A a = aTilde A a := rfl

theorem rhoTilde_bornDual {R : Type*} [CommRing R] (A B r : R) (a b : Fin 4 → R) :
    rhoTilde B A (-r) (-b) a = -rhoTilde A B r a b := by
  simp only [rhoTilde_def, lorentzDot_def, Pi.neg_apply]; ring

private theorem bornDualMat_mul_deformedMetric_mul_transpose {R : Type*} [CommRing R]
    (A B r : R) (a b : Fin 4 → R) :
    bornDualMat R * deformedMetric A B r a b * (bornDualMat R)ᵀ =
      deformedMetric B A (-r) (-b) a := by
  have hcast : ∀ i : Fin 4, ∀ γ : Fin 6,
      bornDualMat R (i.castAdd 2) γ = if γ = i.castAdd 2 then 1 else 0 := fun i γ => by
    simp [bornDualMat, castAdd_ne_four i, castAdd_ne_five i, eq_comm]
  have hr4 : ∀ γ : Fin 6, bornDualMat R 4 γ = if γ = 5 then -1 else 0 := fun _ => by
    simp [bornDualMat]
  have hr5 : ∀ γ : Fin 6, bornDualMat R 5 γ = if γ = 4 then 1 else 0 := fun _ => by
    simp [bornDualMat]
  ext μ ν; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
  · simp [hcast, deformedMetric_apply_castAdd, -eta4_apply]
  · simp [hcast, hr4, deformedMetric_apply_castAdd_five, deformedMetric_apply_castAdd_four]
  · simp [hcast, hr5, deformedMetric_apply_castAdd_four, deformedMetric_apply_castAdd_five]
  · simp [hcast, hr4, deformedMetric_apply_five_castAdd, deformedMetric_apply_four_castAdd]
  · simp [hr4, aTilde_bornDual]
  · simp [hr4, hr5, rhoTilde_bornDual]
  · simp [hcast, hr5, deformedMetric_apply_four_castAdd, deformedMetric_apply_five_castAdd]
  · simp [hr4, hr5, rhoTilde_bornDual]
  · simp [hr5, bTilde_bornDual]

/-- Generalized Born duality preserves `IsSo15gGenerators` on `deformedMetric` with dual
parameters `(B, A, -r, -b, a)` (lines 213–214). -/
theorem bornDualGen_isSo15gGenerators_deformed {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {i A B r : R} {a b : Fin 4 → R} {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i (deformedMetric A B r a b) M) :
    IsSo15gGenerators i (deformedMetric B A (-r) (-b) a) (bornDualGen M) := by
  rw [bornDualGen_eq_congruentGen (R := R)]
  exact hM.congruence (bornDualMat R) (bornDualMat_mul_deformedMetric_mul_transpose A B r a b)

/-- Generalized Born duality invariance of the deformed Yang algebra (lines 213–214). -/
theorem bornDual_deformed_brackets {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i A B r : R} (α β : R) {a b : Fin 4 → R} {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i (deformedMetric A B r a b) M) :
    (∀ j k : Fin 4, ⁅-yangP α M j, -yangP α M k⁆ =
      i • ((α ^ 2 * bTilde B b) • yangM M j k + α • (b j • yangP α M k - b k • yangP α M j))) ∧
    (∀ j k : Fin 4, ⁅yangX β M j, yangX β M k⁆ =
      i • ((β ^ 2 * aTilde A a) • yangM M j k + β • (a j • yangX β M k - a k • yangX β M j))) ∧
    (∀ j k : Fin 4, ⁅-yangP α M j, yangX β M k⁆ =
      i • (eta4 R j k • yangH α β M + (β * a j) • (-yangP α M k) -
        (α * (-b k)) • yangX β M j + (β * α * (-rhoTilde A B r a b)) • yangM M j k)) ∧
    (∀ j : Fin 4, ⁅yangH α β M, -yangP α M j⁆ =
      i • ((α ^ 2 * bTilde B b) • yangX β M j -
        (β * α * (-rhoTilde A B r a b)) • (-yangP α M j) - (α * (-b j)) • yangH α β M)) ∧
    (∀ j : Fin 4, ⁅yangH α β M, yangX β M j⁆ =
      i • (-(β ^ 2 * aTilde A a) • (-yangP α M j) +
        (β * α * (-rhoTilde A B r a b)) • yangX β M j - (β * a j) • yangH α β M)) := by
  have hB := bornDualGen_isSo15gGenerators_deformed hM
  refine ⟨fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j => ?_, fun j => ?_⟩
  · simpa [yangX_bornDualGen, yangM_bornDualGen, aTilde_bornDual, smul_neg, sub_neg_eq_add] using
      deformed_yangX_yangX_bracket hB α j k
  · simpa [yangP_bornDualGen, yangM_bornDualGen, bTilde_bornDual] using
      deformed_yangP_yangP_bracket hB β j k
  · simpa [yangX_bornDualGen, yangP_bornDualGen, yangH_bornDualGen α β hM, yangM_bornDualGen,
      rhoTilde_bornDual] using deformed_yangX_yangP_bracket hB β α j k
  · simpa [yangH_bornDualGen α β hM, yangX_bornDualGen, yangP_bornDualGen, aTilde_bornDual,
      rhoTilde_bornDual] using deformed_yangH_yangX_bracket hB β α j
  · simpa [yangH_bornDualGen α β hM, yangP_bornDualGen, yangX_bornDualGen, bTilde_bornDual,
      rhoTilde_bornDual] using deformed_yangH_yangP_bracket hB β α j

end DeformedErrataAndBornDuality

end Papers.arxiv_2404_01792
