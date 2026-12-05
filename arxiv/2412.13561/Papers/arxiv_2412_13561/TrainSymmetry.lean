module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.MultiLayerPsi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Train-Argument Symmetry of Multi-Layer Partition Functions

Defines `SatisfiesDYBEAt` and `SatisfiesDYBE`, proves the two-row and two-column Yang--Baxter
push lemmas `layerGrid_twoRow_push` and `layerGrid_twoCol_push`, and establishes invariance of
`multiLayerPsiColor` and `multiLayerPsi` in the top-layer spectral parameters `x (Fin.last m)`.

## Main declarations

* `Papers.arxiv_2412_13561.SatisfiesDYBEAt`, `Papers.arxiv_2412_13561.SatisfiesDYBE`:
  restricted and unconditional dynamical Yang--Baxter equations.
* `Papers.arxiv_2412_13561.layerGrid_twoRow_push`,
  `Papers.arxiv_2412_13561.layerGrid_twoCol_push`: multi-column two-row and multi-row
  two-column push identities for `layerGrid`.
* `Papers.arxiv_2412_13561.multiLayerPsiColor_swap_top`,
  `Papers.arxiv_2412_13561.multiLayerPsiColor_perm_top`,
  `Papers.arxiv_2412_13561.multiLayerPsi_swap_top`,
  `Papers.arxiv_2412_13561.multiLayerPsi_perm_top`: train-argument symmetry of
  `multiLayerPsiColor` and `multiLayerPsi` in `x (Fin.last m)`.
-/

public section

open scoped BigOperators
open EllipticDynamicalRMatrix

namespace Papers.arxiv_2412_13561

section DYBE

variable {K : Type*} [CommRing K] {N : ℕ}

/-- Restricted dynamical Yang--Baxter equation for a vertex $R$-matrix family `R` with shift `γ`,
holding at all spectral triples `(z₁, z₂, z₃)` and dynamical parameters `lam` satisfying
`P lam`. -/
def SatisfiesDYBEAt (P : (Fin N → K) → Prop)
    (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) : Prop :=
  ∀ z₁ z₂ z₃ lam, P lam →
    embed12Shifted (fun μ ↦ R z₁ z₂ (lam - Pi.single μ γ)) *
        embed13 (R z₁ z₃ lam) *
        embed23Shifted (fun μ ↦ R z₂ z₃ (lam - Pi.single μ γ)) =
      embed23 (R z₂ z₃ lam) *
        embed13Shifted (fun μ ↦ R z₁ z₃ (lam - Pi.single μ γ)) *
        embed12 (R z₁ z₂ lam)

/-- Unconditional dynamical Yang--Baxter equation for a vertex $R$-matrix family `R` with shift
`γ`. -/
def SatisfiesDYBE
    (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) : Prop :=
  ∀ z₁ z₂ z₃ lam,
    embed12Shifted (fun μ ↦ R z₁ z₂ (lam - Pi.single μ γ)) *
        embed13 (R z₁ z₃ lam) *
        embed23Shifted (fun μ ↦ R z₂ z₃ (lam - Pi.single μ γ)) =
      embed23 (R z₂ z₃ lam) *
        embed13Shifted (fun μ ↦ R z₁ z₃ (lam - Pi.single μ γ)) *
        embed12 (R z₁ z₂ lam)

@[simp]
theorem satisfiesDYBEAt_true_iff
    (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) :
    SatisfiesDYBEAt (fun _ ↦ True) R γ ↔ SatisfiesDYBE R γ :=
  ⟨fun h z₁ z₂ z₃ lam ↦ h z₁ z₂ z₃ lam trivial, fun h z₁ z₂ z₃ lam _ ↦ h z₁ z₂ z₃ lam⟩

/-- Specialization of an unconditional `SatisfiesDYBE` hypothesis to any dynamical parameter
predicate `P`. -/
theorem SatisfiesDYBE.satisfiesDYBEAt
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (h : SatisfiesDYBE R γ) (P : (Fin N → K) → Prop) : SatisfiesDYBEAt P R γ :=
  fun z₁ z₂ z₃ lam _ ↦ h z₁ z₂ z₃ lam

end DYBE

section Helpers

private theorem ice_zero_of {K : Type*} [Zero K] {N : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hIce : IsIceVertex R) (z w : K) (lam : Fin N → K)
    {r t l b : Fin N} (h1 : ¬(r = l ∧ t = b)) (h2 : ¬(r = b ∧ t = l)) :
    R z w lam (r, t) (l, b) = 0 :=
  hIce.eq_zero z w lam (fun h ↦ h1 (Prod.mk.inj h)) (fun h ↦ h2 (Prod.mk.inj h))

private theorem sum_fin2 {K : Type*} [AddCommMonoid K] {α : Type*} [Fintype α]
    (g : (Fin 2 → α) → K) : (∑ f : Fin 2 → α, g f) = ∑ a : α, ∑ b : α, g ![a, b] := by
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv
    { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl } g (fun p ↦ g ![p.1, p.2]) fun _ ↦
    congrArg g (funext fun i ↦ by fin_cases i <;> rfl)]

private theorem sum_fin2_swap {K : Type*} [AddCommMonoid K] {α : Type*} [Fintype α]
    (g : (Fin 2 → α) → K) : (∑ f : Fin 2 → α, g f) = ∑ a : α, ∑ b : α, g ![b, a] := by
  rw [sum_fin2, Finset.sum_comm]

private theorem sum2_sum_comm {K : Type*} [AddCommMonoid K] {α β : Type*} [Fintype α] [Fintype β]
    (F : α → α → β → K) :
    (∑ a : α, ∑ b : α, ∑ p : β, F a b p) = ∑ p : β, ∑ a : α, ∑ b : α, F a b p :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum2_swap {K : Type*} [AddCommMonoid K] {α β : Type*} [Fintype α] [Fintype β]
    (F : α → α → β → β → K) :
    (∑ a : α, ∑ b : α, ∑ c : β, ∑ d : β, F a b c d) =
      ∑ c : β, ∑ d : β, ∑ a : α, ∑ b : α, F a b c d :=
  (sum2_sum_comm (fun a b c ↦ ∑ d, F a b c d)).trans
    (Finset.sum_congr rfl fun _ _ ↦ sum2_sum_comm _)

private theorem sum2_mul_ite_vec {K : Type*} [CommRing K] {N : ℕ} (f : Fin N → Fin N → K)
    (a b : Fin N) :
    (∑ r₁ : Fin N, ∑ r₂ : Fin N, f r₁ r₂ * if ![a, b] = ![r₁, r₂] then 1 else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [h.symm]) (by simp),
    Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  simp

private theorem sum2_ite_vec_mul {K : Type*} [CommRing K] {N : ℕ} (f : Fin N → Fin N → K)
    (a b : Fin N) :
    (∑ l₁ : Fin N, ∑ l₂ : Fin N, (if ![l₂, l₁] = ![b, a] then 1 else 0) * f l₁ l₂) = f a b := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [h]) (by simp),
    Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (by simp)]
  simp

private theorem ice_sum2_diag_left {K : Type*} [CommRing K] {N : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hIce : IsIceVertex R) (z₁ z₂ : K) (Λ : Fin N → K) (c : Fin N) (f : Fin N → Fin N → K) :
    (∑ r₁ : Fin N, ∑ r₂ : Fin N, R z₁ z₂ Λ (c, c) (r₁, r₂) * f r₁ r₂) =
      R z₁ z₂ Λ (c, c) (c, c) * f c c := by
  rw [Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [ice_zero_of hIce _ _ _ (fun e ↦ h e.1.symm) (fun e ↦ h e.2.symm), zero_mul]) (by simp),
    Finset.sum_eq_single c (fun _ _ h ↦ by
      rw [ice_zero_of hIce _ _ _ (fun e ↦ h e.2.symm) (fun e ↦ h e.1.symm), zero_mul]) (by simp)]

private theorem ice_sum2_diag_right {K : Type*} [CommRing K] {N : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hIce : IsIceVertex R) (z₁ z₂ : K) (Λ : Fin N → K) (c : Fin N) (f : Fin N → Fin N → K) :
    (∑ l₁ : Fin N, ∑ l₂ : Fin N, f l₁ l₂ * R z₁ z₂ Λ (l₁, l₂) (c, c)) =
      f c c * R z₁ z₂ Λ (c, c) (c, c) := by
  rw [Finset.sum_eq_single c (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [ice_zero_of hIce _ _ _ (fun e ↦ h e.1) (fun e ↦ h e.1), mul_zero]) (by simp),
    Finset.sum_eq_single c (fun _ _ h ↦ by
      rw [ice_zero_of hIce _ _ _ (fun e ↦ h e.2) (fun e ↦ h e.2), mul_zero]) (by simp)]

private theorem p_sub_sum {K : Type*} [AddCommGroup K] {N : ℕ} {P : (Fin N → K) → Prop}
    {γ : K} (hP_shift : ∀ lam μ, P lam → P (lam - Pi.single μ γ)) :
    ∀ {n : ℕ} (f : Fin n → Fin N) {lam : Fin N → K}, P lam →
      P (lam - ∑ c : Fin n, Pi.single (f c) γ)
  | 0, _, _, hP => by simpa using hP
  | _ + 1, f, lam, hP => by
    rw [Fin.sum_univ_succ, ← sub_sub]
    exact p_sub_sum hP_shift (fun c ↦ f c.succ) (hP_shift lam (f 0) hP)

variable {K : Type*} [CommRing K] {N : ℕ}

private theorem dybe_lhs_entry
    (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ z₁ z₂ z₃ : K)
    (lam : Fin N → K) (p₁ p₂ p₃ q₁ q₂ q₃ : Fin N) :
    (embed12Shifted (fun μ ↦ R z₁ z₂ (lam - Pi.single μ γ)) * embed13 (R z₁ z₃ lam) *
        embed23Shifted (fun μ ↦ R z₂ z₃ (lam - Pi.single μ γ))) (p₁, p₂, p₃) (q₁, q₂, q₃) =
      ∑ r₁, ∑ r₂, R z₁ z₂ (lam - Pi.single p₃ γ) (p₁, p₂) (r₁, r₂) *
        ∑ m₃, R z₁ z₃ lam (r₁, p₃) (q₁, m₃) * R z₂ z₃ (lam - Pi.single q₁ γ) (r₂, m₃) (q₂, q₃) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [embed23Shifted_apply, h]) (by simp)]
  have hterm : ∀ s₂ s₃, (∑ r₁, ∑ r₂, ∑ r₃,
      embed12Shifted (fun μ ↦ R z₁ z₂ (lam - Pi.single μ γ)) (p₁, p₂, p₃) (r₁, r₂, r₃) *
        embed13 (R z₁ z₃ lam) (r₁, r₂, r₃) (q₁, s₂, s₃)) *
      embed23Shifted (fun μ ↦ R z₂ z₃ (lam - Pi.single μ γ)) (q₁, s₂, s₃) (q₁, q₂, q₃) =
    ∑ r₁, R z₁ z₂ (lam - Pi.single p₃ γ) (p₁, p₂) (r₁, s₂) *
      (R z₁ z₃ lam (r₁, p₃) (q₁, s₃) * R z₂ z₃ (lam - Pi.single q₁ γ) (s₂, s₃) (q₂, q₃)) := by
    intro s₂ s₃; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_eq_single s₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [embed13_apply, h]) (by simp),
      Finset.sum_eq_single p₃ (fun _ _ h ↦ by simp [embed12Shifted_apply, h.symm]) (by simp)]
    rw [embed12Shifted_apply, embed13_apply, embed23Shifted_apply]
    simp only [↓reduceIte, mul_assoc]
  simp_rw [hterm]; rw [sum2_sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [← Finset.mul_sum]

private theorem dybe_rhs_entry
    (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ z₁ z₂ z₃ : K)
    (lam : Fin N → K) (p₁ p₂ p₃ q₁ q₂ q₃ : Fin N) :
    (embed23 (R z₂ z₃ lam) * embed13Shifted (fun μ ↦ R z₁ z₃ (lam - Pi.single μ γ)) *
        embed12 (R z₁ z₂ lam)) (p₁, p₂, p₃) (q₁, q₂, q₃) =
      ∑ l₁, ∑ l₂, (∑ r₃, R z₂ z₃ lam (p₂, p₃) (l₂, r₃) *
        R z₁ z₃ (lam - Pi.single l₂ γ) (p₁, r₃) (l₁, q₃)) * R z₁ z₂ lam (l₁, l₂) (q₁, q₂) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [Finset.sum_eq_single q₃ (fun _ _ h ↦ by simp [embed12_apply, h]) (by simp)]
  simp only [embed12_apply, ↓reduceIte]
  refine congrArg (· * R z₁ z₂ lam (l₁, l₂) (q₁, q₂)) ?_
  rw [Finset.sum_eq_single p₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [embed23_apply, h.symm]) (by simp),
    Finset.sum_eq_single l₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [embed13Shifted_apply, h]) (by simp)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [embed23_apply, embed13Shifted_apply]

private theorem singleCol_two
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (z₁ z₂ w : K) (lam : Fin N → K) (q₁ q₂ bot r₁ r₂ top : Fin N) :
    singleCol R γ ![z₁, z₂] w lam ![q₁, q₂] bot ![r₁, r₂] top =
      ∑ m₃, R z₁ w lam (r₁, top) (q₁, m₃) * R z₂ w (lam - Pi.single q₁ γ) (r₂, m₃) (q₂, bot) := by
  rw [singleCol_succ]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [singleCol_succ]; simp only [Matrix.cons_val_zero]
  rw [Finset.sum_eq_single bot (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp

private theorem singleRow_two
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (z w₀ w₁ : K) (lam : Fin N → K) (hIn q₀ q₁ hOut l₀ l₁ : Fin N) :
    singleRow R γ z ![w₀, w₁] lam hIn ![q₀, q₁] hOut ![l₀, l₁] =
      ∑ hMid, R z w₀ lam (hMid, l₀) (hIn, q₀) *
        R z w₁ (lam - Pi.single l₀ γ) (hOut, l₁) (hMid, q₁) := by
  rw [singleRow_succ]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [singleRow_succ]; simp only [Matrix.cons_val_zero]
  rw [Finset.sum_eq_single hOut (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private theorem singleCol2_push {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hDYBE : SatisfiesDYBEAt P R γ) (z₁ z₂ w : K) (lam : Fin N → K) (hP : P lam)
    (p₁ p₂ q₁ q₂ bot top : Fin N) :
    ∑ r₁, ∑ r₂, R z₁ z₂ (lam - Pi.single top γ) (p₁, p₂) (r₁, r₂) *
        singleCol R γ ![z₁, z₂] w lam ![q₁, q₂] bot ![r₁, r₂] top =
      ∑ l₁, ∑ l₂, singleCol R γ ![z₂, z₁] w lam ![l₂, l₁] bot ![p₂, p₁] top *
        R z₁ z₂ lam (l₁, l₂) (q₁, q₂) := by
  have heq := congrArg (fun M ↦ M (p₁, p₂, top) (q₁, q₂, bot)) (hDYBE z₁ z₂ w lam hP)
  rw [dybe_lhs_entry, dybe_rhs_entry] at heq; simp_rw [singleCol_two]; exact heq

private theorem singleRow2_push {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hDYBE : SatisfiesDYBEAt P R γ) (z w₀ w₁ : K) (lam : Fin N → K) (hP : P lam)
    (auxIn₀ auxOut₀ p₀ p₁ q₀ q₁ : Fin N) :
    ∑ l₀, ∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
        singleRow R γ z ![w₀, w₁] lam auxIn₀ ![q₀, q₁] auxOut₀ ![l₀, l₁] =
      ∑ b₀, ∑ b₁, singleRow R γ z ![w₁, w₀] lam auxIn₀ ![b₁, b₀] auxOut₀ ![p₁, p₀] *
        R w₀ w₁ (lam - Pi.single auxIn₀ γ) (b₀, b₁) (q₀, q₁) := by
  have heq := congrArg (fun M ↦ M (auxOut₀, p₀, p₁) (auxIn₀, q₀, q₁)) (hDYBE z w₀ w₁ lam hP)
  rw [dybe_lhs_entry, dybe_rhs_entry] at heq
  have hlhs : (∑ l₀, ∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
        singleRow R γ z ![w₀, w₁] lam auxIn₀ ![q₀, q₁] auxOut₀ ![l₀, l₁]) =
      ∑ hMid, ∑ l₀, (∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
          R z w₁ (lam - Pi.single l₀ γ) (auxOut₀, l₁) (hMid, q₁)) *
        R z w₀ lam (hMid, l₀) (auxIn₀, q₀) := by
    simp_rw [singleRow_two, Finset.mul_sum]; rw [sum2_sum_comm]
    refine Finset.sum_congr rfl fun hMid _ ↦ Finset.sum_congr rfl fun l₀ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ b₀, ∑ b₁, singleRow R γ z ![w₁, w₀] lam auxIn₀ ![b₁, b₀] auxOut₀ ![p₁, p₀] *
        R w₀ w₁ (lam - Pi.single auxIn₀ γ) (b₀, b₁) (q₀, q₁)) =
      ∑ hMid, ∑ b₀, R z w₀ (lam - Pi.single p₁ γ) (auxOut₀, p₀) (hMid, b₀) *
        ∑ b₁, R z w₁ lam (hMid, p₁) (auxIn₀, b₁) *
          R w₀ w₁ (lam - Pi.single auxIn₀ γ) (b₀, b₁) (q₀, q₁) := by
    simp_rw [singleRow_two, Finset.sum_mul]; rw [sum2_sum_comm]
    refine Finset.sum_congr rfl fun hMid _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b₁ _ ↦ by ring
  rw [hlhs, hrhs]; exact heq.symm

end Helpers

section PushLemmas

variable {K : Type*} [CommRing K] {N : ℕ}

/-- Two-row Yang--Baxter push identity across a `N_q`-column `layerGrid`. -/
theorem layerGrid_twoRow_push {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hDYBE : SatisfiesDYBEAt P R γ) (hP_shift : ∀ lam μ, P lam → P (lam - Pi.single μ γ)) :
    ∀ {N_q : ℕ} (z₁ z₂ : K) (w : Fin N_q → K) (lam : Fin N → K), P lam →
    ∀ (q₁ q₂ : Fin N) (botIn : Fin N_q → Fin N) (p₁ p₂ : Fin N) (topOut : Fin N_q → Fin N),
    ∑ r₁, ∑ r₂, R z₁ z₂ (lam - ∑ c : Fin N_q, Pi.single (topOut c) γ) (p₁, p₂) (r₁, r₂) *
        layerGrid R γ ![z₁, z₂] w lam ![q₁, q₂] botIn ![r₁, r₂] topOut =
      ∑ l₁, ∑ l₂, layerGrid R γ ![z₂, z₁] w lam ![l₂, l₁] botIn ![p₂, p₁] topOut *
        R z₁ z₂ lam (l₁, l₂) (q₁, q₂)
  | 0, z₁, z₂, _, lam, _, q₁, q₂, _, p₁, p₂, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, layerGrid_zero]
    rw [sum2_mul_ite_vec (fun r₁ r₂ ↦ R z₁ z₂ lam (p₁, p₂) (r₁, r₂)) q₁ q₂,
      sum2_ite_vec_mul (fun l₁ l₂ ↦ R z₁ z₂ lam (l₁, l₂) (q₁, q₂)) p₁ p₂]
  | n + 1, z₁, z₂, w, lam, hP, q₁, q₂, botIn, p₁, p₂, topOut => by
    have hlam : lam - ∑ c : Fin (n + 1), Pi.single (topOut c) γ =
        lam - Pi.single (topOut 0) γ - ∑ c : Fin n, Pi.single (topOut c.succ) γ := by
      rw [Fin.sum_univ_succ, ← sub_sub]
    have ih := fun m₁ m₂ ↦ layerGrid_twoRow_push hDYBE hP_shift z₁ z₂ (fun c ↦ w c.succ)
      (lam - Pi.single (topOut 0) γ) (hP_shift lam (topOut 0) hP) m₁ m₂
      (fun c ↦ botIn c.succ) p₁ p₂ (fun c ↦ topOut c.succ)
    calc ∑ r₁, ∑ r₂, R z₁ z₂ (lam - ∑ c : Fin (n + 1), Pi.single (topOut c) γ) (p₁, p₂) (r₁, r₂) *
          layerGrid R γ ![z₁, z₂] w lam ![q₁, q₂] botIn ![r₁, r₂] topOut
        = ∑ m₁, ∑ m₂, singleCol R γ ![z₁, z₂] (w 0) lam ![q₁, q₂] (botIn 0) ![m₁, m₂] (topOut 0) *
            ∑ r₁, ∑ r₂, R z₁ z₂ (lam - Pi.single (topOut 0) γ -
                ∑ c : Fin n, Pi.single (topOut c.succ) γ) (p₁, p₂) (r₁, r₂) *
              layerGrid R γ ![z₁, z₂] (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
                ![m₁, m₂] (fun c ↦ botIn c.succ) ![r₁, r₂] (fun c ↦ topOut c.succ) := by
          simp_rw [layerGrid_succ, sum_fin2, Finset.mul_sum]; rw [sum2_swap]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [hlam, mul_left_comm]
      _ = ∑ l₁, ∑ l₂, layerGrid R γ ![z₂, z₁] (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
              ![l₂, l₁] (fun c ↦ botIn c.succ) ![p₂, p₁] (fun c ↦ topOut c.succ) *
            ∑ m₁, ∑ m₂, R z₁ z₂ (lam - Pi.single (topOut 0) γ) (l₁, l₂) (m₁, m₂) *
              singleCol R γ ![z₁, z₂] (w 0) lam ![q₁, q₂] (botIn 0) ![m₁, m₂] (topOut 0) := by
          simp_rw [ih, Finset.mul_sum]; rw [sum2_swap]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_left_comm, mul_comm (singleCol _ _ _ _ _ _ _ _ _)]
      _ = ∑ l₁, ∑ l₂, layerGrid R γ ![z₂, z₁] w lam ![l₂, l₁] botIn ![p₂, p₁] topOut *
            R z₁ z₂ lam (l₁, l₂) (q₁, q₂) := by
          simp_rw [singleCol2_push hDYBE z₁ z₂ (w 0) lam hP, Finset.mul_sum]; rw [sum2_swap]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [layerGrid_succ, sum_fin2_swap, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← mul_assoc, mul_comm (layerGrid _ _ _ _ _ _ _ _ _)]

private theorem layerGridRow_twoCol_push {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hDYBE : SatisfiesDYBEAt P R γ) (hP_shift : ∀ lam μ, P lam → P (lam - Pi.single μ γ)) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → K) (w₀ w₁ : K) (lam : Fin N → K), P lam →
    ∀ (auxIn : Fin K_aux → Fin N) (q₀ q₁ : Fin N) (auxOut : Fin K_aux → Fin N) (p₀ p₁ : Fin N),
    ∑ l₀, ∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
        layerGridRow R γ z ![w₀, w₁] lam auxIn ![q₀, q₁] auxOut ![l₀, l₁] =
      ∑ b₀, ∑ b₁, layerGridRow R γ z ![w₁, w₀] lam auxIn ![b₁, b₀] auxOut ![p₁, p₀] *
        R w₀ w₁ (lam - ∑ a : Fin K_aux, Pi.single (auxIn a) γ) (b₀, b₁) (q₀, q₁)
  | 0, _, w₀, w₁, lam, _, _, q₀, q₁, _, p₀, p₁ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, layerGridRow_zero]
    rw [sum2_mul_ite_vec (fun l₀ l₁ ↦ R w₀ w₁ lam (p₀, p₁) (l₀, l₁)) q₀ q₁,
      sum2_ite_vec_mul (fun b₀ b₁ ↦ R w₀ w₁ lam (b₀, b₁) (q₀, q₁)) p₀ p₁]
  | k + 1, z, w₀, w₁, lam, hP, auxIn, q₀, q₁, auxOut, p₀, p₁ => by
    have hlam : lam - ∑ a : Fin (k + 1), Pi.single (auxIn a) γ =
        lam - Pi.single (auxIn 0) γ - ∑ a : Fin k, Pi.single (auxIn a.succ) γ := by
      rw [Fin.sum_univ_succ, ← sub_sub]
    have ih := fun s₀ s₁ ↦ layerGridRow_twoCol_push hDYBE hP_shift (fun a ↦ z a.succ) w₀ w₁
      (lam - Pi.single (auxIn 0) γ) (hP_shift lam (auxIn 0) hP) (fun a ↦ auxIn a.succ) q₀ q₁
      (fun a ↦ auxOut a.succ) s₀ s₁
    calc ∑ l₀, ∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
          layerGridRow R γ z ![w₀, w₁] lam auxIn ![q₀, q₁] auxOut ![l₀, l₁]
        = ∑ m₀, ∑ m₁, (∑ l₀, ∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
              singleRow R γ (z 0) ![w₀, w₁] lam (auxIn 0) ![m₀, m₁] (auxOut 0) ![l₀, l₁]) *
            layerGridRow R γ (fun a ↦ z a.succ) ![w₀, w₁] (lam - Pi.single (auxIn 0) γ)
              (fun a ↦ auxIn a.succ) ![q₀, q₁] (fun a ↦ auxOut a.succ) ![m₀, m₁] := by
          simp_rw [layerGridRow_succ, sum_fin2, Finset.mul_sum]; rw [sum2_swap]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ s₀, ∑ s₁, singleRow R γ (z 0) ![w₁, w₀] lam (auxIn 0) ![s₁, s₀] (auxOut 0) ![p₁, p₀] *
            ∑ m₀, ∑ m₁, R w₀ w₁ (lam - Pi.single (auxIn 0) γ) (s₀, s₁) (m₀, m₁) *
              layerGridRow R γ (fun a ↦ z a.succ) ![w₀, w₁] (lam - Pi.single (auxIn 0) γ)
                (fun a ↦ auxIn a.succ) ![q₀, q₁] (fun a ↦ auxOut a.succ) ![m₀, m₁] := by
          simp_rw [singleRow2_push hDYBE (z 0) w₀ w₁ lam hP, Finset.sum_mul]; rw [sum2_swap]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = ∑ b₀, ∑ b₁, layerGridRow R γ z ![w₁, w₀] lam auxIn ![b₁, b₀] auxOut ![p₁, p₀] *
            R w₀ w₁ (lam - ∑ a : Fin (k + 1), Pi.single (auxIn a) γ) (b₀, b₁) (q₀, q₁) := by
          simp_rw [ih, Finset.mul_sum]; rw [sum2_swap]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [hlam, layerGridRow_succ, sum_fin2_swap, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Two-column Yang--Baxter push identity across a `K_aux`-row `layerGrid` under the ice rule. -/
theorem layerGrid_twoCol_push {K_aux : ℕ} {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam μ, P lam → P (lam - Pi.single μ γ))
    (z : Fin K_aux → K) (w₀ w₁ : K) (lam : Fin N → K) (hP : P lam)
    (auxIn : Fin K_aux → Fin N) (q₀ q₁ : Fin N) (auxOut : Fin K_aux → Fin N) (p₀ p₁ : Fin N) :
    ∑ l₀, ∑ l₁, R w₀ w₁ lam (p₀, p₁) (l₀, l₁) *
        layerGrid R γ z ![w₀, w₁] lam auxIn ![q₀, q₁] auxOut ![l₀, l₁] =
      ∑ b₀, ∑ b₁, layerGrid R γ z ![w₁, w₀] lam auxIn ![b₁, b₀] auxOut ![p₁, p₀] *
        R w₀ w₁ (lam - ∑ a : Fin K_aux, Pi.single (auxIn a) γ) (b₀, b₁) (q₀, q₁) := by
  simp_rw [layerGrid_eq_layerGridRow hIce]
  exact layerGridRow_twoCol_push hDYBE hP_shift z w₀ w₁ lam hP auxIn q₀ q₁ auxOut p₀ p₁

end PushLemmas


section Slicing

variable {K : Type*} [CommRing K] {N : ℕ}

private theorem layerGrid_cast_cols {K_aux N1 N2 : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hN : N1 = N2) (z : Fin K_aux → K) (w : Fin N2 → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N2 → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N2 → Fin N) :
    layerGrid R γ z (w ∘ Fin.cast hN) lam auxIn (botIn ∘ Fin.cast hN) auxOut
        (topOut ∘ Fin.cast hN) =
      layerGrid R γ z w lam auxIn botIn auxOut topOut := by subst hN; rfl

private theorem layerGridRow_cast_rows {K1 K2 N_q : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hK : K1 = K2) (z : Fin K2 → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn : Fin K2 → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K2 → Fin N) (topOut : Fin N_q → Fin N) :
    layerGridRow R γ (z ∘ Fin.cast hK) w lam (auxIn ∘ Fin.cast hK) botIn
        (auxOut ∘ Fin.cast hK) topOut =
      layerGridRow R γ z w lam auxIn botIn auxOut topOut := by subst hK; rfl

private theorem comp_cast_symm {α : Type*} {n m : ℕ} (h : n = m) (f : Fin n → α) :
    (f ∘ Fin.cast h.symm) ∘ Fin.cast h = f := by subst h; rfl

private theorem append_cast_succ_add_zero {α : Type*} {n₁ n₂ : ℕ}
    (u : Fin (n₁ + 1) → α) (v : Fin n₂ → α) :
    Fin.append u v (Fin.cast (Nat.succ_add n₁ n₂).symm 0) = u 0 :=
  (congrArg (Fin.append u v) (Fin.ext rfl : _ = Fin.castAdd n₂ 0)).trans (Fin.append_left u v 0)

private theorem append_cast_succ_add_succ {α : Type*} {n₁ n₂ : ℕ}
    (u : Fin (n₁ + 1) → α) (v : Fin n₂ → α) :
    (fun c : Fin (n₁ + n₂) ↦ Fin.append u v (Fin.cast (Nat.succ_add n₁ n₂).symm c.succ)) =
      Fin.append (fun c ↦ u c.succ) v := by
  ext c; induction c using Fin.addCases with
  | left i =>
    exact (congrArg (Fin.append u v) (Fin.ext rfl : _ = Fin.castAdd n₂ i.succ)).trans
      ((Fin.append_left u v i.succ).trans (Fin.append_left (fun c ↦ u c.succ) v i).symm)
  | right j =>
    have h : Fin.cast (Nat.succ_add n₁ n₂).symm (Fin.natAdd n₁ j).succ = Fin.natAdd (n₁ + 1) j :=
      Fin.ext (by simp; omega)
    rw [h, Fin.append_right, Fin.append_right]

private theorem layerGrid_append
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K} {K_aux : ℕ} :
    ∀ {n₁ n₂ : ℕ} (z : Fin K_aux → K) (w₁ : Fin n₁ → K) (w₂ : Fin n₂ → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (bot₁ : Fin n₁ → Fin N) (bot₂ : Fin n₂ → Fin N)
    (auxOut : Fin K_aux → Fin N) (top₁ : Fin n₁ → Fin N) (top₂ : Fin n₂ → Fin N),
    layerGrid R γ z (Fin.append w₁ w₂) lam auxIn (Fin.append bot₁ bot₂) auxOut
        (Fin.append top₁ top₂) =
      ∑ mid : Fin K_aux → Fin N, layerGrid R γ z w₁ lam auxIn bot₁ mid top₁ *
        layerGrid R γ z w₂ (lam - ∑ c : Fin n₁, Pi.single (top₁ c) γ) mid bot₂ auxOut top₂
  | 0, n₂, z, w₁, w₂, lam, auxIn, bot₁, bot₂, auxOut, top₁, top₂ => by
    rw [Fin.append_left_nil w₁ w₂ rfl, Fin.append_left_nil bot₁ bot₂ rfl,
      Fin.append_left_nil top₁ top₂ rfl, layerGrid_cast_cols (Nat.zero_add n₂) z w₂]
    simp only [layerGrid_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rw [Finset.sum_eq_single auxIn (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  | n₁ + 1, n₂, z, w₁, w₂, lam, auxIn, bot₁, bot₂, auxOut, top₁, top₂ => by
    have hsn : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := Nat.succ_add n₁ n₂
    have hcast := layerGrid_cast_cols (R := R) (γ := γ) hsn z
      (Fin.append w₁ w₂ ∘ Fin.cast hsn.symm) lam auxIn (Fin.append bot₁ bot₂ ∘ Fin.cast hsn.symm)
      auxOut (Fin.append top₁ top₂ ∘ Fin.cast hsn.symm)
    simp_rw [comp_cast_symm] at hcast
    rw [hcast, layerGrid_succ]
    simp_rw [Function.comp_apply, append_cast_succ_add_zero, append_cast_succ_add_succ,
      layerGrid_append z (fun c ↦ w₁ c.succ) w₂ (lam - Pi.single (top₁ 0) γ), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [layerGrid_succ, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Fin.sum_univ_succ, sub_sub, mul_assoc]

private theorem layerGridRow_append
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K} {N_q : ℕ} :
    ∀ {k₁ k₂ : ℕ} (z₁ : Fin k₁ → K) (z₂ : Fin k₂ → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn₁ : Fin k₁ → Fin N) (auxIn₂ : Fin k₂ → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut₁ : Fin k₁ → Fin N) (auxOut₂ : Fin k₂ → Fin N) (topOut : Fin N_q → Fin N),
    layerGridRow R γ (Fin.append z₁ z₂) w lam (Fin.append auxIn₁ auxIn₂) botIn
        (Fin.append auxOut₁ auxOut₂) topOut =
      ∑ vMid : Fin N_q → Fin N, layerGridRow R γ z₁ w lam auxIn₁ vMid auxOut₁ topOut *
        layerGridRow R γ z₂ w (lam - ∑ a : Fin k₁, Pi.single (auxIn₁ a) γ) auxIn₂ botIn auxOut₂
          vMid
  | 0, k₂, z₁, z₂, w, lam, auxIn₁, auxIn₂, botIn, auxOut₁, auxOut₂, topOut => by
    rw [Fin.append_left_nil z₁ z₂ rfl, Fin.append_left_nil auxIn₁ auxIn₂ rfl,
      Fin.append_left_nil auxOut₁ auxOut₂ rfl, layerGridRow_cast_rows (Nat.zero_add k₂) z₂ w]
    simp only [layerGridRow_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rw [Finset.sum_eq_single topOut (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  | k₁ + 1, k₂, z₁, z₂, w, lam, auxIn₁, auxIn₂, botIn, auxOut₁, auxOut₂, topOut => by
    have hsk : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := Nat.succ_add k₁ k₂
    have hcast := layerGridRow_cast_rows (R := R) (γ := γ) hsk
      (Fin.append z₁ z₂ ∘ Fin.cast hsk.symm) w lam (Fin.append auxIn₁ auxIn₂ ∘ Fin.cast hsk.symm)
      botIn (Fin.append auxOut₁ auxOut₂ ∘ Fin.cast hsk.symm) topOut
    simp_rw [comp_cast_symm] at hcast
    rw [hcast, layerGridRow_succ]
    simp_rw [Function.comp_apply, append_cast_succ_add_zero, append_cast_succ_add_succ,
      layerGridRow_append (fun a ↦ z₁ a.succ) z₂ w (lam - Pi.single (auxIn₁ 0) γ),
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [layerGridRow_succ, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Fin.sum_univ_succ, sub_sub, mul_assoc]

private def slicePref {α : Type*} {L : ℕ} (a : ℕ) (ha : a ≤ L) (f : Fin L → α) : Fin a → α :=
  fun i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 ha⟩

private def sliceMid2 {α : Type*} {L : ℕ} (a : ℕ) (ha : a + 1 < L) (f : Fin L → α) : Fin 2 → α :=
  ![f ⟨a, Nat.lt_of_succ_lt ha⟩, f ⟨a + 1, ha⟩]

private def sliceSuff {α : Type*} {L : ℕ} (a : ℕ) (f : Fin L → α) : Fin (L - (a + 2)) → α :=
  fun i ↦ f ⟨a + 2 + i.1, by omega⟩

private theorem slicePref_const {α : Type*} {L a : ℕ} (ha : a ≤ L) (c : α) :
    slicePref a ha (fun _ : Fin L ↦ c) = fun _ ↦ c := rfl

private theorem sliceSuff_const {α : Type*} {L a : ℕ} (c : α) :
    sliceSuff a (fun _ : Fin L ↦ c) = fun _ ↦ c := rfl

private theorem sliceMid2_fin {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L) (f : Fin L → α) :
    sliceMid2 a.1 ha f = ![f a, f ⟨a.1 + 1, ha⟩] := by ext i; fin_cases i <;> rfl

private theorem slice_append_eq {α : Type*} {L a : ℕ} (ha : a + 1 < L) (f : Fin L → α) :
    Fin.append (Fin.append (slicePref a (by omega) f) (sliceMid2 a ha f)) (sliceSuff a f) =
      f ∘ Fin.cast (by omega : a + 2 + (L - (a + 2)) = L) := by
  ext idx; simp only [Function.comp_apply]
  induction idx using Fin.addCases with
  | left j =>
    rw [Fin.append_left]; induction j using Fin.addCases with
    | left _ => rw [Fin.append_left]; rfl
    | right k => rw [Fin.append_right]; fin_cases k <;> rfl
  | right _ => rw [Fin.append_right]; rfl

private theorem update2_left {α β : Type*} [DecidableEq α] {a j : α} (hne : a ≠ j)
    (f : α → β) (b₀ b₁ : β) : Function.update (Function.update f a b₀) j b₁ a = b₀ := by
  simp [Function.update_of_ne hne]

private theorem update2_cancel {α β : Type*} [DecidableEq α] {a j : α} (hne : a ≠ j)
    (f : α → β) (b₀ b₁ : β) :
    Function.update (Function.update (Function.update (Function.update f a b₀) j b₁)
      a (f a)) j (f j) = f := by
  ext r; by_cases hrj : r = j <;> by_cases hra : r = a <;>
    simp [hrj, hra, hne, Function.update_of_ne]

private theorem slicePref_update2 {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L)
    (f : Fin L → α) (b₀ b₁ : α) :
    slicePref a.1 (by omega) (Function.update (Function.update f a b₀) ⟨a.1 + 1, ha⟩ b₁) =
      slicePref a.1 (by omega) f :=
  funext fun _ ↦ by
    simp only [slicePref]
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]

private theorem sliceMid2_update2 {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L)
    (f : Fin L → α) (b₀ b₁ : α) :
    sliceMid2 a.1 ha (Function.update (Function.update f a b₀) ⟨a.1 + 1, ha⟩ b₁) = ![b₀, b₁] := by
  have hne : a ≠ ⟨a.1 + 1, ha⟩ := Fin.ne_of_val_ne (by simp)
  ext i; fin_cases i
  · simp [sliceMid2, Function.update_of_ne hne,
      show (⟨a.1, Nat.lt_of_succ_lt ha⟩ : Fin L) = a from rfl]
  · simp [sliceMid2]

private theorem sliceSuff_update2 {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L)
    (f : Fin L → α) (b₀ b₁ : α) :
    sliceSuff a.1 (Function.update (Function.update f a b₀) ⟨a.1 + 1, ha⟩ b₁) =
      sliceSuff a.1 f :=
  funext fun _ ↦ by
    simp only [sliceSuff]
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]

private theorem slicePref_swap {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L) (f : Fin L → α) :
    slicePref a.1 (by omega) (f ∘ Equiv.swap a ⟨a.1 + 1, ha⟩) = slicePref a.1 (by omega) f :=
  funext fun _ ↦ by
    simp only [slicePref, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]

private theorem sliceMid2_swap {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L) (f : Fin L → α) :
    sliceMid2 a.1 ha (f ∘ Equiv.swap a ⟨a.1 + 1, ha⟩) = ![f ⟨a.1 + 1, ha⟩, f a] := by
  ext i; fin_cases i <;> simp [sliceMid2]

private theorem sliceSuff_swap {α : Type*} {L : ℕ} (a : Fin L) (ha : a.1 + 1 < L) (f : Fin L → α) :
    sliceSuff a.1 (f ∘ Equiv.swap a ⟨a.1 + 1, ha⟩) = sliceSuff a.1 f :=
  funext fun _ ↦ by
    simp only [sliceSuff, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]

private theorem layerGrid_slice_cols {K_aux N_q : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N) (a : ℕ) (ha : a + 1 < N_q) :
    layerGrid R γ z w lam auxIn botIn auxOut topOut =
      ∑ midL, ∑ midR,
        layerGrid R γ z (slicePref a (by omega) w) lam auxIn
            (slicePref a (by omega) botIn) midL (slicePref a (by omega) topOut) *
          layerGrid R γ z (sliceMid2 a ha w)
            (lam - ∑ c : Fin a, Pi.single (slicePref a (by omega) topOut c) γ)
            midL (sliceMid2 a ha botIn) midR (sliceMid2 a ha topOut) *
          layerGrid R γ z (sliceSuff a w)
            (lam - ∑ c : Fin a, Pi.single (slicePref a (by omega) topOut c) γ -
              (Pi.single (topOut ⟨a, Nat.lt_of_succ_lt ha⟩) γ +
                Pi.single (topOut ⟨a + 1, ha⟩) γ))
            midR (sliceSuff a botIn) auxOut (sliceSuff a topOut) := by
  have hN : a + 2 + (N_q - (a + 2)) = N_q := by omega
  have hsum2 : (∑ c : Fin (a + 2),
      (Pi.single (Fin.append (slicePref a (by omega) topOut) (sliceMid2 a ha topOut) c) γ :
        Fin N → K)) =
      (∑ c : Fin a, Pi.single (slicePref a (by omega) topOut c) γ) +
        (Pi.single (topOut ⟨a, Nat.lt_of_succ_lt ha⟩) γ + Pi.single (topOut ⟨a + 1, ha⟩) γ) := by
    rw [Fin.sum_univ_add]; simp [sliceMid2, Fin.sum_univ_two]
  calc layerGrid R γ z w lam auxIn botIn auxOut topOut
      = layerGrid R γ z (Fin.append (Fin.append (slicePref a (by omega) w) (sliceMid2 a ha w))
            (sliceSuff a w)) lam auxIn
          (Fin.append (Fin.append (slicePref a (by omega) botIn) (sliceMid2 a ha botIn))
            (sliceSuff a botIn)) auxOut
          (Fin.append (Fin.append (slicePref a (by omega) topOut) (sliceMid2 a ha topOut))
            (sliceSuff a topOut)) := by
        rw [← layerGrid_cast_cols hN, ← slice_append_eq ha w, ← slice_append_eq ha botIn,
          ← slice_append_eq ha topOut]
    _ = _ := by
        rw [layerGrid_append]; simp_rw [layerGrid_append, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hsum2, ← sub_sub]

private theorem layerGrid_slice_rows {K_aux N_q : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hIce : IsIceVertex R) (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N) (a : ℕ) (ha : a + 1 < K_aux) :
    layerGrid R γ z w lam auxIn botIn auxOut topOut =
      ∑ vTop, ∑ vBot,
        layerGridRow R γ (slicePref a (by omega) z) w lam
            (slicePref a (by omega) auxIn) vTop (slicePref a (by omega) auxOut) topOut *
          layerGrid R γ (sliceMid2 a ha z) w
            (lam - ∑ r : Fin a, Pi.single (slicePref a (by omega) auxIn r) γ)
            (sliceMid2 a ha auxIn) vBot (sliceMid2 a ha auxOut) vTop *
          layerGridRow R γ (sliceSuff a z) w
            (lam - ∑ r : Fin a, Pi.single (slicePref a (by omega) auxIn r) γ -
              (Pi.single (auxIn ⟨a, Nat.lt_of_succ_lt ha⟩) γ +
                Pi.single (auxIn ⟨a + 1, ha⟩) γ))
            (sliceSuff a auxIn) botIn (sliceSuff a auxOut) vBot := by
  have hK : a + 2 + (K_aux - (a + 2)) = K_aux := by omega
  have hsum2 : (∑ r : Fin (a + 2),
      (Pi.single (Fin.append (slicePref a (by omega) auxIn) (sliceMid2 a ha auxIn) r) γ :
        Fin N → K)) =
      (∑ r : Fin a, Pi.single (slicePref a (by omega) auxIn r) γ) +
        (Pi.single (auxIn ⟨a, Nat.lt_of_succ_lt ha⟩) γ + Pi.single (auxIn ⟨a + 1, ha⟩) γ) := by
    rw [Fin.sum_univ_add]; simp [sliceMid2, Fin.sum_univ_two]
  calc layerGrid R γ z w lam auxIn botIn auxOut topOut
      = layerGridRow R γ (Fin.append (Fin.append (slicePref a (by omega) z) (sliceMid2 a ha z))
            (sliceSuff a z)) w lam
          (Fin.append (Fin.append (slicePref a (by omega) auxIn) (sliceMid2 a ha auxIn))
            (sliceSuff a auxIn)) botIn
          (Fin.append (Fin.append (slicePref a (by omega) auxOut) (sliceMid2 a ha auxOut))
            (sliceSuff a auxOut)) topOut := by
        rw [layerGrid_eq_layerGridRow hIce, ← layerGridRow_cast_rows hK, ← slice_append_eq ha z,
          ← slice_append_eq ha auxIn, ← slice_append_eq ha auxOut]
    _ = _ := by
        rw [layerGridRow_append]; simp_rw [layerGridRow_append, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [hsum2, ← sub_sub, layerGrid_eq_layerGridRow hIce]

private theorem layerGrid_swap_rows_auxOut_const {K_aux N_q : ℕ} {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N → K) (hP : P lam)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N) (cOut : Fin N) (topOut : Fin N_q → Fin N)
    (a : Fin K_aux) (ha : a.1 + 1 < K_aux) :
    let j : Fin K_aux := ⟨a.1 + 1, ha⟩
    let lamMid := lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) auxIn r) γ
    diag (z a) (z j) * layerGrid R γ z w lam auxIn botIn (fun _ ↦ cOut) topOut =
      ∑ l₁, ∑ l₂, layerGrid R γ (z ∘ Equiv.swap a j) w lam
          (Function.update (Function.update auxIn a l₂) j l₁) botIn (fun _ ↦ cOut) topOut *
        R (z a) (z j) lamMid (l₁, l₂) (auxIn a, auxIn j) := by
  dsimp only
  let j : Fin K_aux := ⟨a.1 + 1, ha⟩
  let lamMid := lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) auxIn r) γ
  have hP_mid : P lamMid := p_sub_sum hP_shift (slicePref a.1 (by omega) auxIn) hP
  have hne : a ≠ j := Fin.ne_of_val_ne (by simp [j])
  let pref := fun vTop ↦ layerGridRow R γ (slicePref a.1 (by omega) z) w lam
    (slicePref a.1 (by omega) auxIn) vTop (fun _ ↦ cOut) topOut
  let suff := fun s vBot ↦ layerGridRow R γ (sliceSuff a.1 z) w
    (lamMid - s) (sliceSuff a.1 auxIn) botIn (fun _ ↦ cOut) vBot
  let sOrig : Fin N → K := Pi.single (auxIn a) γ + Pi.single (auxIn j) γ
  trans (∑ vTop, ∑ vBot, ∑ l₁, ∑ l₂, pref vTop *
      layerGrid R γ ![z j, z a] w lamMid ![l₂, l₁] vBot ![cOut, cOut] vTop *
      suff (Pi.single l₂ γ + Pi.single l₁ γ) vBot *
      R (z a) (z j) lamMid (l₁, l₂) (auxIn a, auxIn j))
  · rw [layerGrid_slice_rows hIce z w lam auxIn botIn (fun _ ↦ cOut) topOut a.1 ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun vTop _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun vBot _ ↦ ?_
    simp only [slicePref_const, sliceSuff_const, sliceMid2_fin]
    have hmid : diag (z a) (z j) *
          layerGrid R γ ![z a, z j] w lamMid ![auxIn a, auxIn j] vBot ![cOut, cOut] vTop =
        ∑ l₁, ∑ l₂, layerGrid R γ ![z j, z a] w lamMid ![l₂, l₁] vBot ![cOut, cOut] vTop *
          R (z a) (z j) lamMid (l₁, l₂) (auxIn a, auxIn j) := by
      rw [← hDiag (z a) (z j) _ cOut (p_sub_sum hP_shift vTop hP_mid),
        ← ice_sum2_diag_left hIce (z a) (z j) _ cOut (fun r₁ r₂ ↦
          layerGrid R γ ![z a, z j] w lamMid ![auxIn a, auxIn j] vBot ![r₁, r₂] vTop)]
      exact layerGrid_twoRow_push hDYBE hP_shift (z a) (z j) w lamMid hP_mid
        (auxIn a) (auxIn j) vBot cOut cOut vTop
    rw [← mul_assoc, mul_left_comm (diag (z a) (z j)), hmid]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    by_cases hnz : R (z a) (z j) lamMid (l₁, l₂) (auxIn a, auxIn j) = 0
    · simp [hnz]
    · have hsh : (Pi.single l₂ γ : Fin N → K) + Pi.single l₁ γ = sOrig := by
        dsimp only [sOrig]; rw [add_comm, ← hIce.shift_eq hnz γ]
      rw [hsh]; dsimp only [pref, suff, lamMid, j, sOrig]
      rw [← mul_assoc, mul_right_comm (_ * _) (R (z a) (z ⟨a.1 + 1, ha⟩) _ _ _)]
  rw [sum2_swap]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [layerGrid_slice_rows hIce (z ∘ Equiv.swap a ⟨a.1 + 1, ha⟩) w lam _ botIn
    (fun _ ↦ cOut) topOut a.1 ha, Finset.sum_mul]
  refine Finset.sum_congr rfl fun vTop _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun vBot _ ↦ ?_
  dsimp only [pref, suff]
  rw [slicePref_swap, sliceMid2_swap, sliceSuff_swap, slicePref_update2, sliceMid2_update2,
    sliceSuff_update2, slicePref_const, sliceSuff_const, sliceMid2_fin, update2_left hne,
    Function.update_self]

private theorem layerGrid_swap_cols_botIn_const {K_aux N_q : ℕ} {P : (Fin N → K) → Prop}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N → K) (auxIn : Fin K_aux → Fin N)
    (cBot : Fin N) (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N)
    (a : Fin N_q) (ha : a.1 + 1 < N_q)
    (hP_mid : P (lam - ∑ c : Fin a.1, Pi.single (slicePref a.1 (by omega) topOut c) γ)) :
    let j : Fin N_q := ⟨a.1 + 1, ha⟩
    let lamMid := lam - ∑ c : Fin a.1, Pi.single (slicePref a.1 (by omega) topOut c) γ
    ∑ b₀, ∑ b₁, R (w a) (w j) lamMid (topOut j, topOut a) (b₀, b₁) *
        layerGrid R γ z w lam auxIn (fun _ ↦ cBot) auxOut
          (Function.update (Function.update topOut a b₀) j b₁) =
      layerGrid R γ z (w ∘ Equiv.swap a j) lam auxIn (fun _ ↦ cBot) auxOut topOut *
        diag (w a) (w j) := by
  dsimp only
  let j : Fin N_q := ⟨a.1 + 1, ha⟩
  let lamMid := lam - ∑ c : Fin a.1, Pi.single (slicePref a.1 (by omega) topOut c) γ
  have hne : a ≠ j := Fin.ne_of_val_ne (by simp [j])
  let pref := fun midL ↦ layerGrid R γ z (slicePref a.1 (by omega) w) lam auxIn
    (fun _ ↦ cBot) midL (slicePref a.1 (by omega) topOut)
  let suff := fun midR ↦ layerGrid R γ z (sliceSuff a.1 w)
    (lamMid - (Pi.single (topOut a) γ + Pi.single (topOut j) γ))
    midR (fun _ ↦ cBot) auxOut (sliceSuff a.1 topOut)
  trans (∑ midL, ∑ midR, ∑ b₀, ∑ b₁, pref midL *
      (R (w a) (w j) lamMid (topOut j, topOut a) (b₀, b₁) *
        layerGrid R γ z ![w a, w j] lamMid midL ![cBot, cBot] midR ![b₀, b₁]) * suff midR)
  · trans (∑ b₀, ∑ b₁, ∑ midL, ∑ midR, pref midL *
        (R (w a) (w j) lamMid (topOut j, topOut a) (b₀, b₁) *
          layerGrid R γ z ![w a, w j] lamMid midL ![cBot, cBot] midR ![b₀, b₁]) * suff midR)
    · refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [layerGrid_slice_cols z w lam auxIn (fun _ ↦ cBot) auxOut
        (Function.update (Function.update topOut a b₀) j b₁) a.1 ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun midL _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun midR _ ↦ ?_
      dsimp only [j, pref, suff]
      have h0 : (⟨a.1, Nat.lt_of_succ_lt ha⟩ : Fin N_q) = a := rfl
      have hfa : Function.update (Function.update topOut a b₀) ⟨a.1 + 1, ha⟩ b₁ a = b₀ :=
        update2_left hne topOut b₀ b₁
      have hfj : Function.update (Function.update topOut a b₀)
          ⟨a.1 + 1, ha⟩ b₁ ⟨a.1 + 1, ha⟩ = b₁ := Function.update_self _ _ _
      have hmid_c : sliceMid2 a.1 ha (fun _ : Fin N_q ↦ cBot) = ![cBot, cBot] := by
        ext i; fin_cases i <;> rfl
      rw [slicePref_update2, sliceMid2_update2, sliceSuff_update2, slicePref_const,
        sliceSuff_const, sliceMid2_fin, hmid_c, h0, hfa, hfj]
      by_cases hnz : R (w a) (w ⟨a.1 + 1, ha⟩) lamMid (topOut ⟨a.1 + 1, ha⟩, topOut a) (b₀, b₁) = 0
      · dsimp only [lamMid] at hnz ⊢; rw [hnz]; simp
      · have hsh : (Pi.single b₀ γ : Fin N → K) + Pi.single b₁ γ =
            Pi.single (topOut a) γ + Pi.single (topOut j) γ := by
          rw [hIce.shift_eq hnz γ, add_comm]
        dsimp only [j] at hsh ⊢; rw [hsh]; dsimp only [lamMid]; ring
    exact sum2_swap _
  trans (∑ midL, ∑ midR,
      pref midL * layerGrid R γ z ![w j, w a] lamMid midL ![cBot, cBot] midR ![topOut a, topOut j] *
        suff midR * diag (w a) (w j))
  · refine Finset.sum_congr rfl fun midL _ ↦ Finset.sum_congr rfl fun midR _ ↦ ?_
    have hpush := layerGrid_twoCol_push hIce hDYBE hP_shift z (w a) (w j) lamMid hP_mid
      midL cBot cBot midR (topOut j) (topOut a)
    have hcol :
        (∑ c₀, ∑ c₁, layerGrid R γ z ![w j, w a] lamMid midL ![c₁, c₀] midR ![topOut a, topOut j] *
          R (w a) (w j) (lamMid - ∑ r : Fin K_aux, Pi.single (midL r) γ) (c₀, c₁) (cBot, cBot)) =
        layerGrid R γ z ![w j, w a] lamMid midL ![cBot, cBot] midR ![topOut a, topOut j] *
          diag (w a) (w j) := by
      rw [ice_sum2_diag_right hIce, hDiag (w a) (w j) _ cBot (p_sub_sum hP_shift midL hP_mid)]
    trans (pref midL * (∑ b₀, ∑ b₁, R (w a) (w j) lamMid (topOut j, topOut a) (b₀, b₁) *
        layerGrid R γ z ![w a, w j] lamMid midL ![cBot, cBot] midR ![b₀, b₁]) * suff midR)
    · rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpush, hcol, ← mul_assoc, mul_right_comm (_ * _) (diag (w a) (w j))]
  simp_rw [← Finset.sum_mul]; congr 1
  rw [layerGrid_slice_cols z (w ∘ Equiv.swap a j) lam auxIn (fun _ ↦ cBot) auxOut topOut a.1 ha]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp only [j, pref, suff]
  rw [slicePref_swap, sliceMid2_swap, sliceSuff_swap]
  simp only [slicePref_const, sliceSuff_const, sliceMid2_fin]; rfl

end Slicing

section TrainArgument

private theorem bend_pair_sum_equiv {K : Type*} [AddCommMonoid K] {k_M N : ℕ}
    (a j : Fin k_M) (haj : a ≠ j) (g : (Fin k_M → Fin N) → Fin N → Fin N → K) :
    (∑ bend : Fin k_M → Fin N, ∑ l₁ : Fin N, ∑ l₂ : Fin N, g bend l₁ l₂) =
      ∑ bend' : Fin k_M → Fin N, ∑ b₀ : Fin N, ∑ b₁ : Fin N,
        g (Function.update (Function.update bend' a b₀) j b₁) (bend' j) (bend' a) := by
  have heq : (∑ p : (Fin k_M → Fin N) × Fin N × Fin N, g p.1 p.2.1 p.2.2) =
      ∑ p : (Fin k_M → Fin N) × Fin N × Fin N,
        g (Function.update (Function.update p.1 a p.2.1) j p.2.2) (p.1 j) (p.1 a) :=
    Fintype.sum_equiv
      { toFun := fun p ↦ (Function.update (Function.update p.1 a p.2.2) j p.2.1, p.1 a, p.1 j)
        invFun := fun q ↦ (Function.update (Function.update q.1 a q.2.1) j q.2.2, q.1 j, q.1 a)
        left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (update2_cancel haj _ _ _)
          (Prod.ext (by simp) (by simp [Function.update_of_ne haj]))
        right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (update2_cancel haj _ _ _)
          (Prod.ext (by simp [Function.update_of_ne haj]) (by simp)) }
      (fun p ↦ g p.1 p.2.1 p.2.2) _ fun _ ↦ by
        simp only [Equiv.coe_fn_mk, Function.update_of_ne haj, Function.update_self,
          update2_cancel haj]
  simpa only [Fintype.sum_prod_type] using heq

private theorem slicePref_merged_sum {K : Type*} [AddCommGroup K] {N L₁ K₂ L₂ : ℕ} (γ : K)
    (col_I : Fin L₁ → Fin N) (bend : Fin K₂ → Fin N) (col_II : Fin L₂ → Fin N)
    (a : Fin K₂) (ha : a.1 + 1 < K₂) :
    (∑ c : Fin (L₁ + a.1),
      (Pi.single (slicePref (L₁ + a.1) (by omega) (mergedVarFin col_I bend col_II) c) γ :
        Fin N → K)) =
      (∑ q : Fin L₁, Pi.single (col_I q) γ) +
        ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend r) γ := by
  rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [slicePref, mergedVarFin_left]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [slicePref, Fin.val_natAdd]
    exact congrArg (Pi.single · γ) (mergedVarFin_mid col_I bend col_II ⟨r.1, by omega⟩)

private theorem mergedVarFin_update2 {α : Type*} {L₁ K₂ L₂ : ℕ}
    (vI : Fin L₁ → α) (u : Fin K₂ → α) (vII : Fin L₂ → α)
    (a : Fin K₂) (ha : a.1 + 1 < K₂) (b₀ b₁ : α) :
    mergedVarFin vI (Function.update (Function.update u a b₀) ⟨a.1 + 1, ha⟩ b₁) vII =
      Function.update (Function.update (mergedVarFin vI u vII)
        ⟨L₁ + a.1, by omega⟩ b₀) ⟨L₁ + a.1 + 1, by omega⟩ b₁ := by
  ext idx
  by_cases hja : idx = ⟨L₁ + a.1 + 1, by omega⟩
  · subst hja; simp only [Function.update_self, mergedVarFin_def, show ¬L₁ + a.1 + 1 < L₁ by omega,
      ↓reduceDIte, show L₁ + a.1 + 1 < L₁ + K₂ by omega]
    rw [show (⟨L₁ + a.1 + 1 - L₁, by omega⟩ : Fin K₂) = ⟨a.1 + 1, ha⟩ from Fin.ext (by simp; omega),
      Function.update_self]
  · by_cases hia : idx = ⟨L₁ + a.1, by omega⟩
    · subst hia; have hne : a ≠ ⟨a.1 + 1, ha⟩ := Fin.ne_of_val_ne (by simp)
      simp only [Function.update_of_ne hja, Function.update_self, mergedVarFin_def,
        show ¬L₁ + a.1 < L₁ by omega, ↓reduceDIte, show L₁ + a.1 < L₁ + K₂ by omega]
      rw [show (⟨L₁ + a.1 - L₁, by omega⟩ : Fin K₂) = a from Fin.ext (by simp),
        Function.update_of_ne hne, Function.update_self]
    · rw [Function.update_of_ne hja, Function.update_of_ne hia, mergedVarFin_def, mergedVarFin_def]
      have hva := Fin.val_ne_of_ne hia; have hvj := Fin.val_ne_of_ne hja
      simp only at hva hvj
      split_ifs with h1 h2
      · rfl
      · have hn1 : (⟨idx.1 - L₁, by omega⟩ : Fin K₂) ≠ ⟨a.1 + 1, ha⟩ :=
          Fin.ne_of_val_ne (by simp; omega)
        have hn2 : (⟨idx.1 - L₁, by omega⟩ : Fin K₂) ≠ a := Fin.ne_of_val_ne (by simp; omega)
        rw [Function.update_of_ne hn1, Function.update_of_ne hn2]
      · rfl

private theorem mergedVarFin_swap {α : Type*} {L₁ K₂ L₂ : ℕ}
    (vI : Fin L₁ → α) (u : Fin K₂ → α) (vII : Fin L₂ → α)
    (a : Fin K₂) (ha : a.1 + 1 < K₂) :
    mergedVarFin vI (u ∘ Equiv.swap a ⟨a.1 + 1, ha⟩) vII =
      mergedVarFin vI u vII ∘ Equiv.swap ⟨L₁ + a.1, by omega⟩ ⟨L₁ + a.1 + 1, by omega⟩ := by
  ext idx; simp only [Function.comp_apply]
  by_cases hia : idx = ⟨L₁ + a.1, by omega⟩
  · subst hia; simp only [Equiv.swap_apply_left, mergedVarFin_def, show ¬L₁ + a.1 < L₁ by omega,
      ↓reduceDIte, show L₁ + a.1 < L₁ + K₂ by omega, show ¬L₁ + a.1 + 1 < L₁ by omega,
      show L₁ + a.1 + 1 < L₁ + K₂ by omega, Function.comp_apply]
    rw [show (⟨L₁ + a.1 - L₁, by omega⟩ : Fin K₂) = a from Fin.ext (by simp),
      Equiv.swap_apply_left,
      show (⟨L₁ + a.1 + 1 - L₁, by omega⟩ : Fin K₂) = ⟨a.1 + 1, ha⟩ from Fin.ext (by simp; omega)]
  · by_cases hja : idx = ⟨L₁ + a.1 + 1, by omega⟩
    · subst hja; simp only [Equiv.swap_apply_right, mergedVarFin_def,
        show ¬L₁ + a.1 + 1 < L₁ by omega, ↓reduceDIte, show L₁ + a.1 + 1 < L₁ + K₂ by omega,
        show ¬L₁ + a.1 < L₁ by omega, show L₁ + a.1 < L₁ + K₂ by omega, Function.comp_apply]
      rw [show (⟨L₁ + a.1 + 1 - L₁, by omega⟩ : Fin K₂) = ⟨a.1 + 1, ha⟩ from
          Fin.ext (by simp; omega),
        Equiv.swap_apply_right,
        show (⟨L₁ + a.1 - L₁, by omega⟩ : Fin K₂) = a from Fin.ext (by simp)]
    · rw [Equiv.swap_apply_of_ne_of_ne hia hja, mergedVarFin_def, mergedVarFin_def]
      have hva := Fin.val_ne_of_ne hia; have hvj := Fin.val_ne_of_ne hja
      simp only at hva hvj
      split_ifs with h1 h2
      · rfl
      · have hn1 : (⟨idx.1 - L₁, by omega⟩ : Fin K₂) ≠ a := Fin.ne_of_val_ne (by simp; omega)
        have hn2 : (⟨idx.1 - L₁, by omega⟩ : Fin K₂) ≠ ⟨a.1 + 1, ha⟩ :=
          Fin.ne_of_val_ne (by simp; omega)
        dsimp only [Function.comp_apply]; rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]
      · rfl

private theorem perm_fin_induction_top {n : ℕ} {P : Equiv.Perm (Fin n) → Prop}
    (hone : P 1) (hmul : ∀ τ₁ τ₂, P τ₁ → P τ₂ → P (τ₁ * τ₂))
    (hadj : ∀ (a : Fin n) (ha : a.1 + 1 < n), P (Equiv.swap a ⟨a.1 + 1, ha⟩))
    (σ : Equiv.Perm (Fin n)) : P σ := by
  cases n with
  | zero => rw [Subsingleton.elim σ 1]; exact hone
  | succ n' =>
    have hmem :
        σ ∈ Submonoid.closure (Set.range fun i : Fin n' ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ n']; trivial
    refine Submonoid.closure_induction ?_ hone (fun _ _ _ _ h₁ h₂ ↦ hmul _ _ h₁ h₂) hmem
    rintro _ ⟨i, rfl⟩
    have hi : i.castSucc.1 + 1 < n' + 1 := Nat.succ_lt_succ i.2
    have heq : (⟨i.castSucc.1 + 1, hi⟩ : Fin (n' + 1)) = i.succ := Fin.ext rfl
    dsimp only; rw [← heq]; exact hadj i.castSucc hi

variable {K : Type*} [CommRing K]

private theorem lgm_swap_cols {m' : ℕ} {P : (Fin (m' + 3) → K) → Prop}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    {k_prev k_top L1 L2 : ℕ} (z_prev : Fin k_prev → K) (x_top : Fin k_top → K)
    (yI : Fin L1 → K) (yII : Fin L2 → K) (colI : Fin L1 → Fin (m' + 3))
    (colII : Fin L2 → Fin (m' + 3)) (lam : Fin (m' + 3) → K) (hP : P lam)
    (bendPrev : Fin k_prev → Fin (m' + 3)) (bend' : Fin k_top → Fin (m' + 3))
    (a : Fin k_top) (ha : a.1 + 1 < k_top) :
    let j : Fin k_top := ⟨a.1 + 1, ha⟩
    let lamThis := lam + ∑ q : Fin L1, Pi.single (colI q) γ
    let rowC := (Fin.last m').succ.castSucc
    ∑ b₀, ∑ b₁, R (x_top a) (x_top j)
          (lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend' r) γ)
          (bend' j, bend' a) (b₀, b₁) *
        layerGrid R γ z_prev (mergedVarFin yI x_top yII) lamThis bendPrev
          (fun _ ↦ rowC) (fun _ ↦ rowC)
          (mergedVarFin colI (Function.update (Function.update bend' a b₀) j b₁) colII) =
      layerGrid R γ z_prev (mergedVarFin yI (x_top ∘ Equiv.swap a j) yII) lamThis bendPrev
          (fun _ ↦ rowC) (fun _ ↦ rowC) (mergedVarFin colI bend' colII) *
        diag (x_top a) (x_top j) := by
  let aCol : Fin (L1 + k_top + L2) := ⟨L1 + a.1, by omega⟩
  have haCol : aCol.1 + 1 < L1 + k_top + L2 := by simp [aCol]; omega
  let wM := mergedVarFin yI x_top yII
  let topM := mergedVarFin colI bend' colII
  have hlamMid :
      (lam + ∑ q : Fin L1, Pi.single (colI q) γ) -
          ∑ c : Fin aCol.1, Pi.single (slicePref aCol.1 (by omega) topM c) γ =
        lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend' r) γ := by
    dsimp only [topM, aCol]; rw [slicePref_merged_sum γ colI bend' colII a ha]; abel
  have hP_mid : P ((lam + ∑ q : Fin L1, Pi.single (colI q) γ) -
      ∑ c : Fin aCol.1, Pi.single (slicePref aCol.1 (by omega) topM c) γ) := by
    rw [hlamMid]; exact p_sub_sum hP_shift (slicePref a.1 (by omega) bend') hP
  have hpush := layerGrid_swap_cols_botIn_const diag hIce hDYBE hP_shift hDiag z_prev wM
    (lam + ∑ q : Fin L1, Pi.single (colI q) γ) bendPrev (Fin.last m').succ.castSucc
    (fun _ ↦ (Fin.last m').succ.castSucc) topM aCol haCol hP_mid
  have hwa : wM aCol = x_top a := by simp [wM, aCol]
  have hidx_j : (⟨aCol.1 + 1, haCol⟩ : Fin (L1 + k_top + L2)) =
      ⟨L1 + (⟨a.1 + 1, ha⟩ : Fin k_top).1, by omega⟩ := Fin.ext (by simp [aCol]; omega)
  have hwj : wM ⟨aCol.1 + 1, haCol⟩ = x_top ⟨a.1 + 1, ha⟩ := by
    rw [hidx_j]; exact mergedVarFin_mid yI x_top yII ⟨a.1 + 1, ha⟩
  have hta : topM aCol = bend' a := by simp [topM, aCol]
  have htj : topM ⟨aCol.1 + 1, haCol⟩ = bend' ⟨a.1 + 1, ha⟩ := by
    rw [hidx_j]; exact mergedVarFin_mid colI bend' colII ⟨a.1 + 1, ha⟩
  have hswap_w : wM ∘ Equiv.swap aCol ⟨aCol.1 + 1, haCol⟩ =
      mergedVarFin yI (x_top ∘ Equiv.swap a ⟨a.1 + 1, ha⟩) yII :=
    (mergedVarFin_swap yI x_top yII a ha).symm
  have hupd_top : ∀ b₀ b₁, Function.update (Function.update topM aCol b₀) ⟨aCol.1 + 1, haCol⟩ b₁ =
      mergedVarFin colI (Function.update (Function.update bend' a b₀) ⟨a.1 + 1, ha⟩ b₁) colII :=
    fun b₀ b₁ ↦ (mergedVarFin_update2 colI bend' colII a ha b₀ b₁).symm
  dsimp only at hpush; simp_rw [hlamMid, hwa, hwj, hta, htj, hswap_w, hupd_top] at hpush
  exact hpush

/-- Adjacent transposition symmetry in the top-layer spectral parameters `x (Fin.last m)` for
`multiLayerPsiColor`. -/
theorem multiLayerPsiColor_swap_top {m : ℕ} {P : (Fin (m + 2) → K) → Prop}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin L_top → Fin (m + 2)) (lam : Fin (m + 2) → K) (hP : P lam)
    (a : Fin (k (Fin.last m))) (ha : a.1 + 1 < k (Fin.last m)) :
    let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
    let xSwapped := Function.update x (Fin.last m) (x (Fin.last m) ∘ Equiv.swap a j)
    diag (x (Fin.last m) a) (x (Fin.last m) j) *
        multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top col_I col_II col_top lam =
      multiLayerPsiColor R γ k L_I L_II L_top xSwapped y_I y_II y_top col_I col_II col_top lam *
        diag (x (Fin.last m) a) (x (Fin.last m) j) := by
  cases m with
  | zero =>
    dsimp only; have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [multiLayerPsiColor_zero, multiLayerPsiColor_zero]
    conv_rhs => rw [h0, Function.update_self]
    change diag (x (Fin.last 0) a) (x (Fin.last 0) ⟨a.1 + 1, ha⟩) *
        layerGrid R γ (x (Fin.last 0)) y_top lam (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) col_top = _
    rw [layerGrid_swap_rows_auxOut_const diag hIce hDYBE hP_shift hDiag (x (Fin.last 0)) y_top lam
        hP (fun _ ↦ 0) (fun _ ↦ 1) 1 col_top a ha, ice_sum2_diag_right hIce]
    have hupd : Function.update (Function.update (fun _ : Fin (k (Fin.last 0)) ↦ (0 : Fin 2)) a 0)
        ⟨a.1 + 1, ha⟩ 0 = fun _ ↦ 0 := by
      ext r; by_cases h1 : r = ⟨a.1 + 1, ha⟩ <;> by_cases h2 : r = a <;> simp [h1, h2]
    rw [hupd, hDiag _ _ _ 0 (p_sub_sum hP_shift _ hP)]
  | succ m' =>
    dsimp only
    let j : Fin (k (Fin.last (m' + 1))) := ⟨a.1 + 1, ha⟩
    have hne : a ≠ j := Fin.ne_of_val_ne (by simp [j])
    let xSwapped := Function.update x (Fin.last (m' + 1)) (x (Fin.last (m' + 1)) ∘ Equiv.swap a j)
    let lamThis := lam + ∑ q : Fin (L_I (Fin.last m')), Pi.single (col_I (Fin.last m') q) γ
    let W := lowerLayersWeight R γ m' (fun q ↦ k q.castSucc) (fun q ↦ L_I q.castSucc)
      (fun q ↦ L_II q.castSucc) (fun q ↦ x q.castSucc.castSucc) (x (Fin.last m').castSucc)
      (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
      (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc)
      (fun q ↦ q.castSucc.succ.castSucc) (fun _ ↦ 0) lamThis
    let LGm : (Fin (k (Fin.last (m' + 1))) → K) →
        (Fin (k (Fin.last m').castSucc) → Fin (m' + 3)) →
        (Fin (k (Fin.last (m' + 1))) → Fin (m' + 3)) → K := fun xm bendPrev bend ↦
      layerGrid R γ (x (Fin.last m').castSucc)
        (mergedVarFin (y_I (Fin.last m')) xm (y_II (Fin.last m'))) lamThis bendPrev
        (fun _ ↦ (Fin.last m').succ.castSucc) (fun _ ↦ (Fin.last m').succ.castSucc)
        (mergedVarFin (col_I (Fin.last m')) bend (col_II (Fin.last m')))
    let LGtop : (Fin (k (Fin.last (m' + 1))) → K) →
        (Fin (k (Fin.last (m' + 1))) → Fin (m' + 3)) → K := fun xm bend ↦
      layerGrid R γ xm y_top lam bend
        (fun _ ↦ Fin.last (m' + 2)) (fun _ ↦ Fin.last (m' + 2)) col_top
    have hx_cast : ∀ q : Fin (m' + 1), xSwapped q.castSucc = x q.castSucc := fun q ↦
      Function.update_of_ne (Fin.castSucc_lt_last q).ne _ _
    have hx_last : xSwapped (Fin.last (m' + 1)) = x (Fin.last (m' + 1)) ∘ Equiv.swap a j :=
      Function.update_self _ _ _
    have hlhs_eq :
        multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top col_I col_II col_top lam =
        ∑ bend, (∑ bendPrev, W bendPrev * LGm (x (Fin.last (m' + 1))) bendPrev bend) *
          LGtop (x (Fin.last (m' + 1))) bend := by
      rw [multiLayerPsiColor_def]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· * _) (by rw [lowerLayersWeight_succ]; rfl)
    have hrhs_eq :
        multiLayerPsiColor R γ k L_I L_II L_top xSwapped y_I y_II y_top col_I col_II col_top lam =
          ∑ bend', (∑ bendPrev, W bendPrev *
              LGm (x (Fin.last (m' + 1)) ∘ Equiv.swap a j) bendPrev bend') *
            LGtop (x (Fin.last (m' + 1)) ∘ Equiv.swap a j) bend' := by
      rw [multiLayerPsiColor_def]
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·) ?_ (by rw [hx_last])
      rw [lowerLayersWeight_succ]
      have hsub : (fun q : Fin m' ↦ xSwapped q.castSucc.castSucc) =
          fun q : Fin m' ↦ x q.castSucc.castSucc := funext fun q ↦ hx_cast q.castSucc
      have hlast' := hx_cast (Fin.last m')
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·) ?_ ?_
      · dsimp only [W]; rw [hsub, hlast']; rfl
      · dsimp only [LGm]; rw [hlast', hx_last]
    rw [hlhs_eq, hrhs_eq, Finset.mul_sum]
    have htop_push : ∀ bend,
        diag (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j) *
          ((∑ bendPrev, W bendPrev * LGm (x (Fin.last (m' + 1))) bendPrev bend) *
            LGtop (x (Fin.last (m' + 1))) bend) =
        ∑ l₁, ∑ l₂, (∑ bendPrev, W bendPrev * LGm (x (Fin.last (m' + 1))) bendPrev bend) *
          LGtop (x (Fin.last (m' + 1)) ∘ Equiv.swap a j)
            (Function.update (Function.update bend a l₂) j l₁) *
          R (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j)
            (lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend r) γ)
            (l₁, l₂) (bend a, bend j) := fun bend ↦ by
      have hpush := layerGrid_swap_rows_auxOut_const diag hIce hDYBE hP_shift hDiag
        (x (Fin.last (m' + 1))) y_top lam hP bend (fun _ ↦ Fin.last (m' + 2))
        (Fin.last (m' + 2)) col_top a ha
      rw [mul_left_comm (diag _ _), hpush, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun bend _ ↦ htop_push bend, bend_pair_sum_equiv a j hne,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun bend' _ ↦ ?_
    have hclean : ∀ b₀ b₁,
        (∑ bendPrev, W bendPrev * LGm (x (Fin.last (m' + 1))) bendPrev
            (Function.update (Function.update bend' a b₀) j b₁)) *
          LGtop (x (Fin.last (m' + 1)) ∘ Equiv.swap a j)
            (Function.update (Function.update (Function.update (Function.update bend' a b₀) j b₁)
              a (bend' a)) j (bend' j)) *
          R (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j)
            (lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega)
              (Function.update (Function.update bend' a b₀) j b₁) r) γ)
            (bend' j, bend' a)
            (Function.update (Function.update bend' a b₀) j b₁ a,
              Function.update (Function.update bend' a b₀) j b₁ j) =
        ∑ bendPrev, (W bendPrev * (R (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j)
            (lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend' r) γ)
            (bend' j, bend' a) (b₀, b₁) *
          LGm (x (Fin.last (m' + 1))) bendPrev
            (Function.update (Function.update bend' a b₀) j b₁))) *
            LGtop (x (Fin.last (m' + 1)) ∘ Equiv.swap a j) bend' := fun b₀ b₁ ↦ by
      have hpref : slicePref a.1 (by omega)
          (Function.update (Function.update bend' a b₀) j b₁) =
          slicePref a.1 (by omega) bend' := slicePref_update2 a ha bend' b₀ b₁
      rw [update2_cancel hne, update2_left hne, Function.update_self]
      simp_rw [hpref]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_right_comm (_ * _), mul_assoc (W _), mul_comm (LGm _ _ _)]
    have hcol_push : ∀ bendPrev,
        (∑ b₀, ∑ b₁, R (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j)
            (lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend' r) γ)
            (bend' j, bend' a) (b₀, b₁) *
            LGm (x (Fin.last (m' + 1))) bendPrev
              (Function.update (Function.update bend' a b₀) j b₁)) =
        LGm (x (Fin.last (m' + 1)) ∘ Equiv.swap a j) bendPrev bend' *
          diag (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j) := fun bendPrev ↦
      lgm_swap_cols diag hIce hDYBE hP_shift hDiag (x (Fin.last m').castSucc)
        (x (Fin.last (m' + 1))) (y_I (Fin.last m')) (y_II (Fin.last m'))
        (col_I (Fin.last m')) (col_II (Fin.last m')) lam hP bendPrev bend' a ha
    simp_rw [hclean]; rw [sum2_sum_comm]; simp_rw [← Finset.sum_mul]
    have hinner :
        (∑ bendPrev, ∑ b₀, ∑ b₁, W bendPrev *
            (R (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j)
              (lam - ∑ r : Fin a.1, Pi.single (slicePref a.1 (by omega) bend' r) γ)
              (bend' j, bend' a) (b₀, b₁) *
            LGm (x (Fin.last (m' + 1))) bendPrev
              (Function.update (Function.update bend' a b₀) j b₁))) =
        (∑ bendPrev, W bendPrev * LGm (x (Fin.last (m' + 1)) ∘ Equiv.swap a j) bendPrev bend') *
          diag (x (Fin.last (m' + 1)) a) (x (Fin.last (m' + 1)) j) := by
      simp_rw [← Finset.mul_sum, hcol_push, ← mul_assoc, ← Finset.sum_mul]
    rw [hinner, mul_right_comm]

/-- Full permutation symmetry in the top-layer spectral parameters `x (Fin.last m)` for
`multiLayerPsiColor` over a commutative domain, provided `diag` is nonvanishing on distinct
top-layer parameters. -/
theorem multiLayerPsiColor_perm_top [IsDomain K] {m : ℕ} {P : (Fin (m + 2) → K) → Prop}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin L_top → Fin (m + 2)) (lam : Fin (m + 2) → K) (hP : P lam)
    (hdiag_ne : ∀ u v : Fin (k (Fin.last m)), u ≠ v →
      diag (x (Fin.last m) u) (x (Fin.last m) v) ≠ 0)
    (σ : Equiv.Perm (Fin (k (Fin.last m)))) :
    multiLayerPsiColor R γ k L_I L_II L_top
        (Function.update x (Fin.last m) (x (Fin.last m) ∘ σ))
        y_I y_II y_top col_I col_II col_top lam =
      multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top col_I col_II col_top lam := by
  have hgen : ∀ τ : Equiv.Perm (Fin (k (Fin.last m))), ∀ xTop : Fin (k (Fin.last m)) → K,
      (∀ u v, u ≠ v → diag (xTop u) (xTop v) ≠ 0) →
      multiLayerPsiColor R γ k L_I L_II L_top
          (Function.update x (Fin.last m) (xTop ∘ τ)) y_I y_II y_top col_I col_II col_top lam =
        multiLayerPsiColor R γ k L_I L_II L_top
          (Function.update x (Fin.last m) xTop) y_I y_II y_top col_I col_II col_top lam := by
    refine perm_fin_induction_top (P := fun τ ↦ ∀ xTop : Fin (k (Fin.last m)) → K,
        (∀ u v, u ≠ v → diag (xTop u) (xTop v) ≠ 0) →
        multiLayerPsiColor R γ k L_I L_II L_top (Function.update x (Fin.last m) (xTop ∘ τ))
            y_I y_II y_top col_I col_II col_top lam =
          multiLayerPsiColor R γ k L_I L_II L_top (Function.update x (Fin.last m) xTop)
            y_I y_II y_top col_I col_II col_top lam)
      (fun _ _ ↦ rfl) (fun τ₁ τ₂ h₁ h₂ xTop hne ↦ ?_) (fun a ha xTop hne ↦ ?_)
    · have hcomp : xTop ∘ ⇑(τ₁ * τ₂) = (xTop ∘ τ₁) ∘ τ₂ := rfl
      rw [hcomp, h₂ (xTop ∘ τ₁) (fun u v huv ↦ hne (τ₁ u) (τ₁ v) (τ₁.injective.ne huv)),
        h₁ xTop hne]
    · have hswap := multiLayerPsiColor_swap_top diag hIce hDYBE hP_shift hDiag k L_I L_II L_top
        (Function.update x (Fin.last m) xTop) y_I y_II y_top col_I col_II col_top lam hP a ha
      dsimp only at hswap
      rw [Function.update_self, Function.update_idem] at hswap
      exact (mul_left_cancel₀ (hne a ⟨a.1 + 1, ha⟩ (Fin.ne_of_val_ne (by simp)))
        (hswap.trans (mul_comm _ _))).symm
  simpa [Function.update_eq_self] using hgen σ (x (Fin.last m)) hdiag_ne

/-- Adjacent transposition symmetry in the top-layer spectral parameters `x (Fin.last m)` for
`multiLayerPsi`. -/
theorem multiLayerPsi_swap_top {m : ℕ} {P : (Fin (m + 2) → K) → Prop}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K) (hP : P lam)
    (a : Fin (k (Fin.last m))) (ha : a.1 + 1 < k (Fin.last m)) :
    let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
    let xSwapped := Function.update x (Fin.last m) (x (Fin.last m) ∘ Equiv.swap a j)
    diag (x (Fin.last m) a) (x (Fin.last m) j) *
        multiLayerPsi R γ k L_I L_II L_top x y_I y_II y_top I lam =
      multiLayerPsi R γ k L_I L_II L_top xSwapped y_I y_II y_top I lam *
        diag (x (Fin.last m) a) (x (Fin.last m) j) := by
  dsimp only; rw [multiLayerPsi_def, multiLayerPsi_def]
  exact multiLayerPsiColor_swap_top diag hIce hDYBE hP_shift hDiag k L_I L_II L_top x y_I y_II
    y_top _ _ _ lam hP a ha

/-- Full permutation symmetry in the top-layer spectral parameters `x (Fin.last m)` for
`multiLayerPsi` over a commutative domain, provided `diag` is nonvanishing on distinct
top-layer parameters. -/
theorem multiLayerPsi_perm_top [IsDomain K] {m : ℕ} {P : (Fin (m + 2) → K) → Prop}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (diag : K → K → K) (hIce : IsIceVertex R) (hDYBE : SatisfiesDYBEAt P R γ)
    (hP_shift : ∀ lam' μ, P lam' → P (lam' - Pi.single μ γ))
    (hDiag : ∀ z₁ z₂ Λ c, P Λ → R z₁ z₂ Λ (c, c) (c, c) = diag z₁ z₂)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K) (hP : P lam)
    (hdiag_ne : ∀ u v : Fin (k (Fin.last m)), u ≠ v →
      diag (x (Fin.last m) u) (x (Fin.last m) v) ≠ 0)
    (σ : Equiv.Perm (Fin (k (Fin.last m)))) :
    multiLayerPsi R γ k L_I L_II L_top
        (Function.update x (Fin.last m) (x (Fin.last m) ∘ σ))
        y_I y_II y_top I lam =
      multiLayerPsi R γ k L_I L_II L_top x y_I y_II y_top I lam := by
  rw [multiLayerPsi_def, multiLayerPsi_def]
  exact multiLayerPsiColor_perm_top diag hIce hDYBE hP_shift hDiag k L_I L_II L_top x y_I y_II
    y_top _ _ _ lam hP hdiag_ne σ

end TrainArgument

end Papers.arxiv_2412_13561

